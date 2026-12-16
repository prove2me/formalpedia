-- Prove2me | solution 1 for ApproxStabilizerRank.bell_triangle_price
-- status  : ACCEPTED   (prove)
-- author  : @wdaochen
-- created : 2026-12-16T01:34:23.324234+00:00
-- url     : https://prove2.me/submissions/8001e157-1372-4c41-b1bd-e7440b2a7b3c

import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_a2.hex_4b.Def_OAIQ843VT013

/-!
An elementary decomposition of simultaneous product Pauli eigenspaces.
The matrices at the two sites need not be written in the standard Pauli basis.
-/

noncomputable section
open Matrix
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq J]

abbrev Mat (A B : Type) := Matrix A B ℂ
abbrev Sq (A : Type) := Mat A A

lemma factor_projection (P : Sq X) (hP : P * P = P) :
    ∃ (d : ℕ) (E : Mat X (Fin d)) (R : Mat (Fin d) X),
      E * R = P ∧ R * E = 1 ∧ (d : ℂ) = P.trace := by
  let f := P.toLin'
  have hf : f.comp f = f := by rw [← Matrix.toLin'_mul, hP]
  let W := LinearMap.range f
  let e := (Module.finBasis ℂ W).equivFun
  let i := W.subtype.comp e.symm.toLinearMap
  let q := e.toLinearMap.comp f.rangeRestrict
  have hi : i.comp q = f := by
    apply LinearMap.ext
    intro x
    change ((e.symm (e (f.rangeRestrict x)) : W) : X → ℂ) = f x
    rw [e.symm_apply_apply]
    rfl
  have hq : q.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e (f.rangeRestrict (e.symm x)) = x
    conv_rhs => rw [← e.apply_symm_apply x]
    apply congrArg e
    apply Subtype.ext
    obtain ⟨z,hz⟩ := (e.symm x).property
    change f (e.symm x : X → ℂ) = _
    rw [← hz]
    exact DFunLike.congr_fun hf z
  have her : i.toMatrix' * q.toMatrix' = P := by
    rw [← LinearMap.toMatrix'_comp, hi, LinearMap.toMatrix'_toLin']
  have hre : q.toMatrix' * i.toMatrix' = 1 := by
    rw [← LinearMap.toMatrix'_comp, hq, LinearMap.toMatrix'_id]
  refine ⟨_, _, _, her, hre, ?_⟩
  rw [← her, Matrix.trace_mul_comm, hre, Matrix.trace_one, Fintype.card_fin]

def cut (P : Sq X) : Sq X := (2 : ℂ)⁻¹ • (1 + P)

lemma cut_add (P : Sq X) : cut P + cut (-P) = 1 := by
  unfold cut
  rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma cut_square {P : Sq X} (hp : P * P = 1) : cut P * cut P = cut P := by
  unfold cut
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add P, hp, one_mul, mul_one,
    add_comm P, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma cut_trace {P : Sq X} (ht : P.trace = 0) :
    (2 : ℂ) * (cut P).trace = Fintype.card X := by
  simp [cut, Matrix.trace_smul, ht]

structure Half (P : Sq X) where
  d : ℕ
  E : Mat X (Fin d)
  R : Mat (Fin d) X
  er : E * R = cut P
  re : R * E = 1
  size : Fintype.card X = 2 * d

lemma half_exists {P : Sq X} (hp : P * P = 1) (ht : P.trace = 0) : Nonempty (Half P) := by
  obtain ⟨d,E,R,er,re,tr⟩ := factor_projection _ (cut_square hp)
  refine ⟨⟨d,E,R,er,re,?_⟩⟩
  have h := cut_trace ht
  rw [← tr] at h
  exact_mod_cast h.symm


lemma cut_comm {P A : Sq X} (h : A * P = P * A) :
    A * cut P = cut P * A := by
  simp [cut, Matrix.mul_smul, Matrix.smul_mul, h, mul_add, add_mul]

lemma cut_swap {P B : Sq X} (hb : B * B = 1) (h : B * P = -(P * B)) :
    B * cut P * B = cut (-P) := by
  simp only [cut, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, h, neg_mul,
    Matrix.mul_assoc, hb, Matrix.mul_one]

namespace Half
variable {P : Sq X} (u : Half P)

lemma pos [Nonempty X] : 0 < u.d := by
  have h := Fintype.card_pos (α := X)
  rw [u.size] at h
  omega

lemma rcut : u.R * cut P = u.R := by
  rw [← u.er, ← Matrix.mul_assoc, u.re, Matrix.one_mul]

lemma cute : cut P * u.E = u.E := by
  rw [← u.er, Matrix.mul_assoc, u.re, Matrix.mul_one]

def liftOp (A : Sq X) : Sq (Fin u.d) := u.R * A * u.E

lemma liftOp_R {A : Sq X} (h : A * P = P * A) :
    u.liftOp A * u.R = u.R * A := by
  rw [liftOp, Matrix.mul_assoc, u.er, Matrix.mul_assoc, cut_comm h,
    ← Matrix.mul_assoc, u.rcut]

lemma liftOp_mul {A B : Sq X} (h : A * P = P * A) :
    u.liftOp A * u.liftOp B = u.liftOp (A * B) := by
  change u.liftOp A * (u.R * B * u.E) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u.liftOp_R h, Matrix.mul_assoc u.R A B]
  rfl

lemma liftOp_invol {A : Sq X} (h : A * P = P * A) (ha : A * A = 1) :
    u.liftOp A * u.liftOp A = 1 := by
  rw [u.liftOp_mul h, ha, liftOp, Matrix.mul_one, u.re]

lemma liftOp_smul (c : ℂ) (A : Sq X) :
    u.liftOp (c • A) = c • u.liftOp A := by
  simp only [liftOp, Matrix.mul_smul, Matrix.smul_mul]

lemma liftOp_scalar {A : Sq X} {c : ℂ} (ha : A = c • (1 : Sq X)) :
    u.liftOp A = c • (1 : Sq (Fin u.d)) := by
  rw [ha, u.liftOp_smul, liftOp, Matrix.mul_one, u.re]

lemma liftOp_trace {A : Sq X} (ha : A.trace = 0) (hpa : (P * A).trace = 0) :
    (u.liftOp A).trace = 0 := by
  rw [liftOp, Matrix.trace_mul_cycle, u.er]
  simp [cut, Matrix.smul_mul, add_mul, ha, hpa]

lemma liftOp_comm {A B : Sq X} (hA : A * P = P * A) (hB : B * P = P * B)
    {c : ℂ} (h : A * B = c • (B * A)) :
    u.liftOp A * u.liftOp B = c • (u.liftOp B * u.liftOp A) := by
  rw [u.liftOp_mul hA, u.liftOp_mul hB, h, u.liftOp_smul]
end Half

/-- Apply matrices on the two different sites of a slice. -/
def act {X' Y' : Type} (A : Mat X' X) (B : Mat Y' Y) (M : Mat X Y) : Mat X' Y' :=
  A * M * Bᵀ

lemma act_act {X' Y' X'' Y'' : Type} [Fintype X'] [Fintype Y']
    (A : Mat X'' X') (B : Mat Y'' Y') (C : Mat X' X) (D : Mat Y' Y) (M : Mat X Y) :
    act A B (act C D M) = act (A * C) (B * D) M := by
  simp only [act, Matrix.transpose_mul, Matrix.mul_assoc]

lemma act_one (M : Mat X Y) : act (1 : Sq X) (1 : Sq Y) M = M := by simp [act]

lemma cut_pass {A : Sq X} {B : Sq Y} {M : Mat X Y}
    (h : act A B M = M) (hb : B * B = 1) :
    A * M = M * Bᵀ := by
  calc
    _ = (A * M * Bᵀ) * Bᵀ := by rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hb]; simp
    _ = _ := congrArg (fun x : Mat X Y => x * Bᵀ) h

lemma cut_pass' {A : Sq X} {B : Sq Y} {M : Mat X Y} (h : A * M = M * Bᵀ) :
    cut A * M = M * (cut B)ᵀ := by
  simp only [cut, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, h]

lemma cut_block {A : Sq X} {B : Sq Y} {M : Mat X Y} (h : A * M = M * Bᵀ)
    (hb : B * B = 1) : act (cut A) (cut B) M = cut A * M := by
  rw [act, cut_pass' h, Matrix.mul_assoc, ← Matrix.transpose_mul, cut_square hb]

lemma cut_split {A : Sq X} {B : Sq Y} {M : Mat X Y}
    (h : act A B M = M) (hb : B * B = 1) :
    M = act (cut A) (cut B) M + act (cut (-A)) (cut (-B)) M := by
  have he := cut_pass h hb
  rw [cut_block he hb, cut_block (A := -A) (B := -B) (by simp [he]) (by simp [hb]),
    ← Matrix.add_mul, cut_add, Matrix.one_mul]


lemma act_exchange {A C : Sq X} {B D : Sq Y} {M : Mat X Y}
    (hc : C * C = 1) (hd : D * D = 1)
    (hca : C * A = -(A * C)) (hdb : D * B = -(B * D))
    (hcd : act C D M = M) :
    act C D (act (cut A) (cut B) M) = act (cut (-A)) (cut (-B)) M := by
  conv_lhs =>
    arg 3
    arg 3
    rw [← hcd]
  rw [act_act, act_act, cut_swap hc hca, cut_swap hd hdb]

lemma act_fix_left {A : Sq X} {B : Sq Y} {M : Mat X Y}
    (h : act A B M = M) (hb : B * B = 1) (he : B = 1) :
    cut A * M = M := by
  rw [cut_pass' (cut_pass h hb), he]
  have he' : cut (1 : Sq Y) = 1 := by
    unfold cut
    rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [he', Matrix.transpose_one, Matrix.mul_one]

abbrev F := ZMod 2

def signF (t : F) : ℂ := (-1)^t.val

lemma two_cases (t : F) : t = 0 ∨ t = 1 := by
  revert t
  decide

@[simp] lemma sign_zero : signF 0 = 1 := by simp [signF]
@[simp] lemma sign_one : signF 1 = -1 := by simp [signF, show (1 : F).val = 1 by decide]
lemma sign_add (s t : F) : signF (s+t) = signF s * signF t := by
  rcases two_cases s with rfl|rfl <;> rcases two_cases t with rfl|rfl <;>
    simp [show (1:F)+1 = 0 by decide]

@[simp] lemma sign_sq (t : F) : signF t * signF t = 1 := by
  rcases two_cases t with rfl|rfl <;> simp

lemma act_sign {A : Sq X} {B : Sq Y} {M : Mat X Y} {t : F}
    (h : act A B M = M) : act (signF t • A) (signF t • B) M = M := by
  rw [act, Matrix.smul_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sign_sq, one_smul]
  exact h

section Groups
variable {G : Type} [AddCommGroup G] [Module F G] [Fintype G]

omit [Fintype G] in
lemma double_zero (a : G) : a + a = 0 := by
  have h : ((1:F)+1) • a = 0 := by rw [show (1:F)+1 = 0 by decide, zero_smul]
  simpa only [add_smul, one_smul] using h

lemma card_kernel (f : G →ₗ[F] F) (a : G) (ha : f a = 1) :
    Fintype.card G = 2 * Fintype.card (LinearMap.ker f) := by
  let e : G ≃ F × LinearMap.ker f :=
    { toFun := fun g => (f g, ⟨g - f g • a, by simp [LinearMap.mem_ker, ha]⟩)
      invFun := fun z => (z.2:G) + z.1 • a
      left_inv := fun g => sub_add_cancel .. 
      right_inv := by
        rintro ⟨t,x⟩
        have hx : f x = 0 := x.property
        apply Prod.ext
        · simp [ha,hx]
        · apply Subtype.ext
          simp [ha,hx] }
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]

lemma sliced_subspace (a : G) (ha : a ≠ 0) (ξ : G →ₗ[F] F) (hξ : ξ a = 0) :
    ∃ K : Submodule F G, a ∉ K ∧ (∀ g ∈ K, ξ g = 0) ∧
      Fintype.card G = (if ξ = 0 then 2 else 4) * Fintype.card K := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F ha
  by_cases he : ξ = 0
  · refine ⟨LinearMap.ker f, ?_, ?_, ?_⟩
    · simp [LinearMap.mem_ker,hf]
    · simp [he]
    · simpa [he] using card_kernel f a hf
  have hex : ∃ b, ξ b = 1 := by
    by_contra! h
    exact he (LinearMap.ext fun x => (two_cases _).resolve_right (h x))
  obtain ⟨b,hb⟩ := hex
  let S := LinearMap.ker ξ
  let T := LinearMap.ker (f.domRestrict S)
  let K := T.map S.subtype
  have hi : Function.Injective S.subtype := Subtype.val_injective
  have hc : Fintype.card T = Fintype.card K :=
    Fintype.card_congr (Submodule.equivMapOfInjective S.subtype hi T).toEquiv
  refine ⟨K, ?_, ?_, ?_⟩
  · rintro ⟨z,hz,e⟩
    have hfz : f (S.subtype z) = 0 := hz
    exact one_ne_zero (hf.symm.trans ((congrArg f e).symm.trans hfz))
  · rintro g ⟨z,_,rfl⟩
    exact z.property
  · have he' : Fintype.card S = 2 * Fintype.card T :=
      card_kernel (f.domRestrict S) ⟨a,hξ⟩ hf
    rw [if_neg he, card_kernel ξ b hb, ← hc]
    change 2 * Fintype.card S = 4 * Fintype.card T
    omega
end Groups


section Checks
variable {G : Type} [AddCommGroup G] [Module F G]

structure Form (G : Type) [AddCommGroup G] [Module F G] where
  b : G → (G →ₗ[F] F)
  alt : ∀ a, b a a = 0
  sym : ∀ a g, b a g = b g a

def Form.restrict (s : Form G) (K : Submodule F G) : Form K where
  b a := (s.b a.val).domRestrict K
  alt a := s.alt _
  sym a g := s.sym _ _

structure PauliRep (s : Form G) (P : G → Sq X) : Prop where
  unit : P 0 = 1
  invol : ∀ a, P a * P a = 1
  product : ∀ a g, ∃ c : ℂ, P a * P g = c • P (a+g)
  swap : ∀ a g, P g * P a = signF (s.b a g) • (P a * P g)

def Regular (P : G → Sq X) := ∀ a, a ≠ 0 → (P a).trace = 0
def AlmostRegular (P : G → Sq X) := ∀ a, P a = 1 ∨ (P a).trace = 0

variable {s : Form G} {P : G → Sq X} {Q : G → Sq Y}

lemma PauliRep.tr_pair (hp : PauliRep s P) (ht : Regular P)
    {a g : G} (h : g ≠ a) : (P a * P g).trace = 0 := by
  obtain ⟨c,e⟩ := hp.product a g
  have hne : a+g ≠ 0 := fun he => h (add_left_cancel (he.trans (double_zero a).symm))
  rw [e, Matrix.trace_smul, ht _ hne, smul_zero]

lemma PauliRep.comm {a g : G} (hp : PauliRep s P) (h : s.b a g = 0) :
    P g * P a = P a * P g := by rw [hp.swap a, h, sign_zero, one_smul]

lemma PauliRep.anti {a g : G} (hp : PauliRep s P) (h : s.b a g = 1) :
    P g * P a = -(P a * P g) := by rw [hp.swap a, h, sign_one, neg_one_smul]

lemma PauliRep.central [Nonempty X] (hp : PauliRep s P) {a : G} (h : P a = 1) :
    s.b a = 0 := by
  apply LinearMap.ext
  intro g
  change s.b a g = 0
  rcases two_cases (s.b a g) with h0|h1
  · exact h0
  have hm := hp.anti h1
  rw [h, Matrix.mul_one, Matrix.one_mul] at hm
  have he : (1 : Sq X) = -1 := by
    calc
      _ = P g * P g := (hp.invol _).symm
      _ = -P g * P g := congrArg (· * P g) hm
      _ = _ := by rw [neg_mul, hp.invol]
  have hz : (1 : ℂ) = -1 := by
    let i : X := Classical.arbitrary X
    simpa using congrArg (fun m : Sq X => m i i) he
  norm_num at hz

lemma PauliRep.sub (hp : PauliRep s P) (K : Submodule F G) :
    PauliRep (s.restrict K) (fun g : K => P g.val) where
  unit := hp.unit
  invol g := hp.invol _
  product a g := hp.product _ _
  swap a g := hp.swap _ _

section Reduction
variable {a : G} {A : Sq X} {B : Sq Y} (K : Submodule F G)

def halfRep (P : G → Sq X) (u : Half A) (g : K) := u.liftOp (P g.val)

lemma PauliRep.comm' (hp : PauliRep s P)
    (hA : ∃ c : ℂ, A = c • P a)
    (hK : ∀ g ∈ K, s.b a g = 0) (g : K) : P g.val * A = A * P g.val := by
  obtain ⟨c,rfl⟩ := hA
  rw [Matrix.mul_smul, Matrix.smul_mul, hp.comm (hK _ g.property)]

lemma PauliRep.half (hp : PauliRep s P)
    (hA : ∃ c : ℂ, A = c • P a)
    (hK : ∀ g ∈ K, s.b a g = 0) (u : Half A) :
    PauliRep (s.restrict K) (halfRep K P u) := by
  have hm := hp.comm' K hA hK
  constructor
  · change u.liftOp (P 0) = _
    rw [hp.unit, Half.liftOp, Matrix.mul_one, u.re]
  · intro g
    exact u.liftOp_invol (hm g) (hp.invol _)
  · intro g t
    obtain ⟨c,hc⟩ := hp.product g.val t.val
    refine ⟨c, ?_⟩
    unfold halfRep
    rw [u.liftOp_mul (hm g), hc, u.liftOp_smul]
    rfl
  · intro g t
    exact u.liftOp_comm (hm t) (hm g) (hp.swap g.val t.val)

lemma PauliRep.reg_half (hp : PauliRep s P) (ht : Regular P)
    (hA : ∃ c : ℂ, A = c • P a)
    (hK : a ∉ K) (u : Half A) : Regular (halfRep K P u) := by
  intro g hg
  have hne : g.val ≠ a := fun e => hK (e ▸ g.property)
  refine u.liftOp_trace (ht g.val (fun h => hg (Subtype.ext h))) ?_
  obtain ⟨c,hc⟩ := hA
  rw [hc, Matrix.smul_mul, Matrix.trace_smul, hp.tr_pair ht hne, smul_zero]

lemma PauliRep.weak (hp : PauliRep s P) (ht : Regular P) : AlmostRegular P := by
  intro g
  by_cases hg : g = 0
  · exact Or.inl (hg ▸ hp.unit)
  · exact Or.inr (ht _ hg)

lemma stable_half {M : Mat X Y} (h : act (P a) (Q a) M = M) (u : Half A) (v : Half B)
    (hx : P a * A = A * P a) (hy : Q a * B = B * Q a) :
    act (u.liftOp (P a)) (v.liftOp (Q a)) (act u.R v.R M) = act u.R v.R M := by
  rw [act_act, u.liftOp_R hx, v.liftOp_R hy, ← act_act, h]

end Reduction
end Checks

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open Matrix
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor

namespace ApproxStabilizerRank.PlaneProof

variable {X Y Z I J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
variable {a b c : Plane} {p : ℝ}

def face (a b c : Plane) (X Y Z : Type) : Layout Plane ((X × Y) × Z) :=
  ((Layout.atom a X).prod (Layout.atom b Y)).prod (Layout.atom c Z)

def entries (M : Z → Mat X Y) (x : (X × Y) × Z) : ℂ :=
  M x.2 x.1.1 x.1.2

lemma face_width (a b c : Plane) (X Y Z : Type) :
    Width (face a b c X Y Z).supp (perim3 a b c) := by
  refine (width_triangle a b c).subset ?_
  rintro s ⟨x,y,h⟩
  by_contra hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact h ⟨⟨fun e => (hs.1 e).elim, fun e => (hs.2.1 e).elim⟩,
    fun e => (hs.2.2 e).elim⟩

lemma face_any (a b c : Plane) (M : Z → Mat X Y) :
    TP (face a b c X Y Z) (entries M) (dist a c * bits X + dist b c * bits Y) := by
  refine ((tp_wire a c X).tmul (tp_wire b c Y)).res ?_
  rw [Layout.res_iff]
  let L := ((Layout.wire a c X).prod (Layout.wire b c Y)).prod (face a b c X Y Z)
  let D := ((X × X) × (Y × Y)) × ((X × Y) × Z)
  let ea : D → ℂ := fun x => if x.1.1.1 = x.2.1.1 then 1 else 0
  let eb : D → ℂ := fun x => if x.1.2.1 = x.2.1.2 then 1 else 0
  let ec : D → ℂ := fun x => M x.2.2 x.1.1.2 x.1.2.2
  have ha : L.At a ea := by
    intro x y h
    unfold ea
    rw [h.1.1.1 rfl, h.2.1.1 rfl]
  have hb : L.At b eb := by
    intro x y h
    unfold eb
    rw [h.1.2.1 rfl, h.2.1.2 rfl]
  have hc : L.At c ec := by
    intro x y h
    unfold ec
    rw [h.1.1.2 rfl, h.1.2.2 rfl, h.2.2 rfl]
  refine ⟨_, (ha.pure.mul hb.pure).mul hc.pure, ?_⟩
  rintro ⟨⟨x,y⟩,z⟩
  simp [tmul, wire, entries, ea, eb, ec, Fintype.sum_prod_type, ite_mul, mul_ite]

lemma face_act {M : Z → Mat X Y} (h : TP (face a b c X Y Z) (entries M) p)
    (A : Mat I X) (B : Mat J Y) :
    TP (face a b c I J Z) (entries fun z => act A B (M z)) p := by
  apply h.res
  rw [Layout.res_iff]
  let L := (face a b c X Y Z).prod (face a b c I J Z)
  let D := ((X × Y) × Z) × ((I × J) × Z)
  let ea : D → ℂ := fun x => A x.2.1.1 x.1.1.1
  let eb : D → ℂ := fun x => B x.2.1.2 x.1.1.2
  let ec : D → ℂ := fun x => if x.1.2 = x.2.2 then 1 else 0
  have ha : L.At a ea := by
    intro x y h
    unfold ea
    rw [h.1.1.1 rfl, h.2.1.1 rfl]
  have hb : L.At b eb := by
    intro x y h
    unfold eb
    rw [h.1.1.2 rfl, h.2.1.2 rfl]
  have hc : L.At c ec := by
    intro x y h
    unfold ec
    rw [h.1.2 rfl, h.2.2 rfl]
  refine ⟨_, (ha.pure.mul hb.pure).mul hc.pure, ?_⟩
  rintro ⟨⟨x,y⟩,z⟩
  simp [entries, ea, eb, ec, Fintype.sum_prod_type, mul_ite, act, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring


lemma face_wire {M : Z → Mat X Y} (h : TP (face a b c X Y Z) (entries M) p)
    (A : Bool → Mat I X) (B : Bool → Mat J Y) :
    TP (face a b c I J Z)
      (entries fun z => act (A true) (B true) (M z) + act (A false) (B false) (M z))
      (p + dist a b) := by
  have hh := (tp_wire a b Bool).tmul h
  rw [bits_bool, mul_one, add_comm] at hh
  apply hh.res
  rw [Layout.res_iff]
  let L := ((Layout.wire a b Bool).prod (face a b c X Y Z)).prod (face a b c I J Z)
  let D := ((Bool × Bool) × ((X × Y) × Z)) × ((I × J) × Z)
  let ea : D → ℂ := fun x => A x.1.1.1 x.2.1.1 x.1.2.1.1
  let eb : D → ℂ := fun x => B x.1.1.2 x.2.1.2 x.1.2.1.2
  let ec : D → ℂ := fun x => if x.1.2.2 = x.2.2 then 1 else 0
  have ha : L.At a ea := by
    intro x y h
    unfold ea
    rw [h.1.1.1 rfl, h.1.2.1.1 rfl, h.2.1.1 rfl]
  have hb : L.At b eb := by
    intro x y h
    unfold eb
    rw [h.1.1.2 rfl, h.1.2.1.2 rfl, h.2.1.2 rfl]
  have hc : L.At c ec := by
    intro x y h
    unfold ec
    rw [h.1.2.2 rfl, h.2.2 rfl]
  refine ⟨_, (ha.pure.mul hb.pure).mul hc.pure, ?_⟩
  rintro ⟨⟨x,y⟩,z⟩
  have he (k : Bool) :
      act (A k) (B k) (M z) x y =
        ∑ i, ∑ j, M z i j * (A k x i * B k y j) := by
    simp only [act, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp [entries, ea, eb, ec, Fintype.sum_prod_type, mul_ite, tmul, wire, Fintype.sum_bool, he]

lemma face_add {M N : Z → Mat X Y}
    (h : TP (face a b c X Y Z) (entries M) p)
    (g : TP (face a b c X Y Z) (entries N) p) :
    TP (face a b c X Y Z) (entries fun z => M z + N z) (p + perim3 a b c) := by
  let T : Bool → (X × Y) × Z → ℂ := fun i => if i then entries M else entries N
  have hT (i : Bool) : TP (face a b c X Y Z) (T i) p := by cases i; exact g; exact h
  have hv := TP.sum (face_width a b c X Y Z) hT
  rw [bits_bool, mul_one] at hv
  exact hv.congr fun x => by simp [Fintype.sum_bool, T, entries]

lemma bits_half {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (h : Fintype.card A = 2 * Fintype.card B) : bits A = 1 + bits B := by
  have e : Fintype.card A = Fintype.card (Bool × B) := by simpa
  rw [bits_congr (Fintype.equivOfCardEq e), bits_prod, bits_bool]

lemma bits_quarter {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (h : Fintype.card A = 4 * Fintype.card B) : bits A = 2 + bits B := by
  have e : Fintype.card A = 2 * Fintype.card (Bool × B) := by
    simp
    omega
  rw [bits_half e, bits_prod, bits_bool]
  ring

/-- Two unit sides, with the remaining side of length 2x. -/
structure Triangle (a b c : Plane) (x : ℝ) : Prop where
  left : dist a c = 1
  right : dist b c = 1
  base : dist a b = 2*x
  pos : 0 ≤ x
  small : x ≤ 1

lemma Triangle.width {x : ℝ} (h : Triangle a b c x) :
    perim3 a b c = 1+x := by
  rw [perim3, h.base, h.right, dist_comm c, h.left]
  ring

lemma Half.bits [DecidableEq X] [Nonempty X] {P : Sq X} (u : Half P) :
    OAI.NumberTheory.Transcendence.Tensor.bits X =
      1 + OAI.NumberTheory.Transcendence.Tensor.bits (Fin u.d) := by
  letI : NeZero u.d := ⟨u.pos.ne'⟩
  exact bits_half (by simpa using u.size)


variable {x : ℝ}
variable {G : Type} [Fintype G] [AddCommGroup G] [Module F G]
variable [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]

def CheckBound (a b c : Plane) (x : ℝ) (Z : Type) (n : ℕ) : Prop :=
  ∀ {G X Y : Type} [Fintype G] [AddCommGroup G] [Module F G]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {s : Form G} {P : G → Sq X} {Q : G → Sq Y} {M : Z → Mat X Y},
  Fintype.card G = n → PauliRep s P → PauliRep s Q →
  Regular P → AlmostRegular Q →
  (∀ g z, act (P g) (Q g) (M z) = M z) →
  TP (face a b c X Y Z) (entries M) (bits X + bits Y - (1-x)*bits G)

variable {s : Form G} {P : G → Sq X} {Q : G → Sq Y} {M : Z → Mat X Y}

lemma local_step (ht : Triangle a b c x) (hp : PauliRep s P) (hq : PauliRep s Q)
    (rp : Regular P) (rq : AlmostRegular Q)
    (hM : ∀ g z, act (P g) (Q g) (M z) = M z)
    (ih : ∀ n < Fintype.card G, CheckBound a b c x Z n)
    (g : G) (hg : g ≠ 0) (hgq : Q g = 1) :
    TP (face a b c X Y Z) (entries M) (bits X + bits Y - (1-x)*bits G) := by
  obtain ⟨K,hK,hc,hk⟩ := sliced_subspace g hg (s.b g) (s.alt g)
  rw [if_pos (hq.central hgq)] at hk
  have hb := bits_half hk
  have hlt : Fintype.card K < Fintype.card G := by
    have := Fintype.card_pos (α := K)
    omega
  obtain ⟨u⟩ := half_exists (hp.invol g) (rp g hg)
  letI : NeZero u.d := ⟨u.pos.ne'⟩
  have he : ∃ t : ℂ, P g = t • P g := ⟨1, (one_smul ℂ _).symm⟩
  let N (z : Z) := act u.R (1 : Sq Y) (M z)
  have hs (i : K) (z : Z) :
      act (halfRep K P u i) (Q i.val) (N z) = N z := by
    simp only [N, halfRep, act_act, u.liftOp_R (hp.comm (hc _ i.property)), Matrix.mul_one]
    have h := act_act u.R (1 : Sq Y) (P i.val) (Q i.val) (M z)
    rw [hM, Matrix.one_mul] at h
    exact h.symm
  have hn := ih _ hlt rfl (hp.half K he hc u) (hq.sub K) (hp.reg_half K rp he hK u)
    (fun i => rq i.val) hs
  have he' (z : Z) : act u.E (1 : Sq Y) (N z) = M z := by
    unfold N
    rw [act_act, u.er, Matrix.one_mul, act, Matrix.transpose_one, Matrix.mul_one]
    exact act_fix_left (hM g z) (hq.invol g) hgq
  refine ((face_act hn u.E (1 : Sq Y)).congr ?_).mono ?_
  · rintro ⟨⟨i,j⟩,z⟩
    exact congrArg (fun m : Mat X Y => m i j) (he' z)
  · rw [hb, u.bits]
    linarith [ht.pos]

lemma two_halves (hp : PauliRep s P) (hq : PauliRep s Q)
    (rp : Regular P) (rq : Regular Q)
    (hM : ∀ g z, act (P g) (Q g) (M z) = M z)
    (ih : ∀ n < Fintype.card G, CheckBound a b c x Z n)
    (g : G) (K : Submodule F G) (hK : g ∉ K) (hc : ∀ i ∈ K, s.b g i = 0)
    (hlt : Fintype.card K < Fintype.card G)
    {A : Sq X} {B : Sq Y}
    (hA : ∃ t : ℂ, A = t • P g) (hB : ∃ t : ℂ, B = t • Q g)
    (u : Half A) (v : Half B) :
    TP (face a b c (Fin u.d) (Fin v.d) Z)
      (entries fun z => act u.R v.R (M z))
      (bits (Fin u.d) + bits (Fin v.d) - (1-x)*bits K) := by
  letI : NeZero u.d := ⟨u.pos.ne'⟩
  letI : NeZero v.d := ⟨v.pos.ne'⟩
  have q' := hq.half K hB hc v
  apply ih _ hlt rfl (hp.half K hA hc u) q' (hp.reg_half K rp hA hK u)
    (q'.weak (hq.reg_half K rq hB hK v))
  intro i z
  exact stable_half (hM i.val z) u v (hp.comm' K hA hc i) (hq.comm' K hB hc i)


lemma pair_step (ht : Triangle a b c x) (hp : PauliRep s P) (hq : PauliRep s Q)
    (rp : Regular P) (rq : Regular Q)
    (hM : ∀ g z, act (P g) (Q g) (M z) = M z)
    (ih : ∀ n < Fintype.card G, CheckBound a b c x Z n)
    (g : G) (hg : g ≠ 0) :
    TP (face a b c X Y Z) (entries M) (bits X + bits Y - (1-x)*bits G) := by
  obtain ⟨K,hK,hc,hk⟩ := sliced_subspace g hg (s.b g) (s.alt g)
  have hlt : Fintype.card K < Fintype.card G := by
    have := Fintype.card_pos (α := K)
    split at hk <;> omega
  obtain ⟨u⟩ := half_exists (hp.invol g) (rp g hg)
  obtain ⟨v⟩ := half_exists (hq.invol g) (rq g hg)
  have he : ∃ t : ℂ, P g = t • P g := ⟨1, (one_smul ℂ _).symm⟩
  have hf : ∃ t : ℂ, Q g = t • Q g := ⟨1, (one_smul ℂ _).symm⟩
  have hpos := two_halves hp hq rp rq hM ih g K hK hc hlt he hf u v
  let N (z : Z) := act (cut (P g)) (cut (Q g)) (M z)
  have hn (z : Z) : act u.E v.E (act u.R v.R (M z)) = N z := by
    rw [act_act, u.er, v.er]
  have h1 := face_act hpos u.E v.E
  by_cases hzero : s.b g = 0
  · rw [if_pos hzero] at hk
    obtain ⟨u'⟩ := half_exists (P := -P g) (by simp [hp.invol]) (by simp [rp g hg])
    obtain ⟨v'⟩ := half_exists (P := -Q g) (by simp [hq.invol]) (by simp [rq g hg])
    have he' : ∃ t : ℂ, -P g = t • P g := ⟨-1, (neg_one_smul ℂ _).symm⟩
    have hf' : ∃ t : ℂ, -Q g = t • Q g := ⟨-1, (neg_one_smul ℂ _).symm⟩
    have hneg := two_halves hp hq rp rq hM ih g K hK hc hlt he' hf' u' v'
    have h2 := face_act hneg u'.E v'.E
    have hx : bits (Fin u'.d) = bits (Fin u.d) := by linarith [u.bits, u'.bits]
    have hy : bits (Fin v'.d) = bits (Fin v.d) := by linarith [v.bits, v'.bits]
    rw [hx,hy] at h2
    have h3 := face_add h1 h2
    refine (h3.congr ?_).mono ?_
    · rintro ⟨⟨i,j⟩,z⟩
      unfold entries
      simp only [act_act, u.er, v.er, u'.er, v'.er]
      exact congrArg (fun m : Mat X Y => m i j) (cut_split (hM g z) (hq.invol g)).symm
    · rw [bits_half hk, u.bits, v.bits, ht.width]
      linarith
  · rw [if_neg hzero] at hk
    obtain ⟨d,hd⟩ : ∃ d, s.b g d = 1 := by
      by_contra! h
      exact hzero (LinearMap.ext fun i => (two_cases _).resolve_right (h i))
    let L : Bool → Mat X (Fin u.d) := fun i => if i then u.E else P d * u.E
    let R : Bool → Mat Y (Fin v.d) := fun i => if i then v.E else Q d * v.E
    have hh := face_wire hpos L R
    refine (hh.congr ?_).mono ?_
    · rintro ⟨⟨i,j⟩,z⟩
      have h2 := act_exchange (hp.invol d) (hq.invol d) (hp.anti hd) (hq.anti hd) (hM d z)
      have h3 := cut_split (hM g z) (hq.invol g)
      rw [← h2] at h3
      change (act u.E v.E (act u.R v.R (M z)) +
        act (P d * u.E) (Q d * v.E) (act u.R v.R (M z))) i j = M z i j
      rw [← act_act, hn]
      exact congrArg (fun m : Mat X Y => m i j) h3.symm
    · rw [bits_quarter hk, u.bits, v.bits, ht.base]
      linarith

theorem price_by_checks (ht : Triangle a b c x) (n : ℕ) :
    CheckBound a b c x Z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G X Y _ _ _ _ _ _ _ _ _ s P Q M hn hp hq rp rq hm
    subst n
    by_cases hs : Subsingleton G
    · have he := face_any a b c M
      rw [ht.left, ht.right, one_mul, one_mul] at he
      simpa [bits_subsingleton] using he
    obtain ⟨g,hg⟩ : ∃ g : G, g ≠ 0 := by
      by_contra! h
      exact hs ⟨fun g h' => (h g).trans (h h').symm⟩
    by_cases hr : Regular Q
    · exact pair_step ht hp hq rp hr hm ih g hg
    · unfold Regular at hr
      push Not at hr
      obtain ⟨d,hd,hdq⟩ := hr
      exact local_step ht hp hq rp rq hm ih d hd ((rq d).resolve_right hdq)

end ApproxStabilizerRank.PlaneProof
end

/-!
Binary characters, projective translation symmetries, and postselection.
-/
noncomputable section
open scoped BigOperators Classical ComplexConjugate
namespace ApproxStabilizerRank.PlaneProof

variable {V W U H : Type}
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable [AddCommGroup U] [Module F U] [AddCommGroup H] [Module F H]

abbrev Dual (V : Type) [AddCommGroup V] [Module F V] := V →ₗ[F] F

@[simp] lemma sign_nonzero (t : F) : signF t ≠ 0 := by
  rcases two_cases t with rfl|rfl <;> simp
@[simp] lemma sign_star (t : F) : star (signF t) = signF t := by
  rcases two_cases t with rfl|rfl <;> simp
@[simp] lemma sign_abs (t : F) : ‖signF t‖ = 1 := by
  rcases two_cases t with rfl|rfl <;> simp

def cat (l : Dual V) (r : Dual W) : Dual (V × W) :=
  l.coprod r

@[simp] lemma cat_apply (l : Dual V) (r : Dual W) (x : V × W) :
    cat l r x = l x.1 + r x.2 := rfl

/-- A projective translation symmetry need not have trivial phase. -/
def Symmetry (f : V → ℂ) (u : V) (l : Dual V) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ x, f (x + u) = c * signF (l x) * f x

def AffinePhase (f : V → ℂ) : Prop :=
  ∀ x u, f x ≠ 0 → f (x + u) ≠ 0 → ∃ l, Symmetry f u l

lemma Symmetry.zero (f : V → ℂ) : Symmetry f 0 0 :=
  ⟨1, one_ne_zero, fun x => by simp⟩

lemma Symmetry.add {f : V → ℂ} {u v : V} {l m : Dual V}
    (h : Symmetry f u l) (k : Symmetry f v m) :
    Symmetry f (u+v) (l+m) := by
  obtain ⟨a,ha,hf⟩ := h
  obtain ⟨b,hb,hg⟩ := k
  refine ⟨a * b * signF (m u), by simp [ha,hb], fun x => ?_⟩
  rw [← add_assoc, hg, hf, map_add, LinearMap.add_apply, sign_add, sign_add]
  ring

lemma AffinePhase.pull {f : V → ℂ} (hf : AffinePhase f) (L : W →ₗ[F] V) :
    AffinePhase (fun w => f (L w)) := by
  intro x u hx hu
  dsimp only at hx hu
  rw [map_add] at hu
  obtain ⟨l,c,hc,hl⟩ := hf _ (L u) hx hu
  exact ⟨l.comp L,c,hc,fun w => by dsimp only; rw [map_add]; exact hl _⟩

lemma AffinePhase.smul {f : V → ℂ} (hf : AffinePhase f) (a : ℂ) :
    AffinePhase (fun w => a * f w) := by
  intro x u hx hu
  obtain ⟨l,c,hc,hl⟩ := hf _ _ (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hu)
  exact ⟨l,c,hc,fun w => by dsimp only; rw [hl w]; ring⟩

lemma sign_orthogonal [Fintype V] (l : Dual V) (h : l ≠ 0) :
    (∑ x, signF (l x)) = 0 := by
  obtain ⟨v,hv⟩ : ∃ v, l v = 1 := by
    by_contra! hn
    exact h (LinearMap.ext fun x => (two_cases _).resolve_right (hn x))
  have hh := Equiv.sum_comp (Equiv.addRight v) fun x => signF (l x)
  simp only [Equiv.coe_addRight, map_add, sign_add, hv, sign_one, mul_neg_one,
    Finset.sum_neg_distrib] at hh
  linear_combination -hh / 2

lemma sign_orthogonal' [Fintype H] (p : H → Dual V)
    (lin : ∀ a b, p (a+b) = p a + p b)
    (sep : ∀ x : V, x ≠ 0 → ∃ a, p a x = 1) (x : V) :
    (∑ a, signF (p a x)) = if x = 0 then (Fintype.card H : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  obtain ⟨v,hv⟩ := sep x h
  have hh := Equiv.sum_comp (Equiv.addRight v) fun a => signF (p a x)
  simp only [Equiv.coe_addRight, lin, LinearMap.add_apply, sign_add, hv, sign_one,
    mul_neg_one, Finset.sum_neg_distrib] at hh
  linear_combination -hh / 2

variable [Fintype V]

def corr (f : V → ℂ) (u : V) (l : Dual V) : ℂ :=
  ∑ x, star (f x) * f (x + u) * signF (l x)

def Flat (f : V → ℂ) : Prop :=
  ∀ u l, corr f u l ≠ 0 → Symmetry f u l


lemma has_character {f : V → ℂ} {v : V} (h : f v ≠ 0) :
    ∃ l : Dual V, (∑ x, f x * signF (l x)) ≠ 0 := by
  letI : Fintype (Dual V) := Fintype.ofInjective (fun l : Dual V => ⇑l) DFunLike.coe_injective
  have horth := sign_orthogonal' (H := Dual V) (fun a => a)
    (fun _ _ => rfl) (fun _ hx => Module.Projective.exists_dual_eq_one F hx)
  by_contra! hn
  have hs : (∑ l : Dual V, (∑ x, f x * signF (l x)) * signF (l v)) = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [hn, zero_mul]
  simp_rw [Finset.sum_mul, mul_assoc, ← sign_add, ← map_add] at hs
  rw [Finset.sum_comm] at hs
  simp_rw [← Finset.mul_sum, horth] at hs
  have hx (x : V) : x + v = 0 ↔ x = v :=
    ⟨fun he => add_right_cancel (he.trans (double_zero v).symm),
      fun e => e ▸ double_zero _⟩
  simp [hx, h, Fintype.card_ne_zero] at hs

lemma Flat.affine {f : V → ℂ} (hf : Flat f) : AffinePhase f := by
  intro x u hx hu
  obtain ⟨l,hl⟩ := has_character (v := x) (f := fun v => star (f v) * f (v+u))
    (mul_ne_zero (star_ne_zero.mpr hx) hu)
  exact ⟨l,hf u l hl⟩

lemma phase_norm {c : ℂ} {x u : V} {l : Dual V} {f : V → ℂ} (hx : f x ≠ 0)
    (h : ∀ x, f (x+u) = c * signF (l x) * f x) : ‖c‖ = 1 := by
  have hh : f x = c * signF (l (x+u)) * (c * signF (l x) * f x) := by
    calc
      _ = f ((x+u)+u) := by rw [add_assoc, double_zero, add_zero]
      _ = _ := by rw [h (x+u), h x]
  have he := congrArg norm hh
  simp only [norm_mul, sign_abs, mul_one, ← mul_assoc] at he
  have hs : 1 = ‖c‖ * ‖c‖ := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
    ((one_mul _).trans he)
  nlinarith [norm_nonneg c]

lemma sym_norm {f : V → ℂ} {u : V} {l : Dual V} (h : Symmetry f u l) (x : V) :
    ‖f (x+u)‖ = ‖f x‖ := by
  obtain ⟨c,_,hc⟩ := h
  by_cases hx : f x = 0
  · rw [hc, hx, mul_zero]
  rw [hc, norm_mul, norm_mul, sign_abs, phase_norm hx hc, mul_one, one_mul]

lemma star_prod (x : ℂ) : star x * x = (‖x‖ : ℂ)^2 := by
  rw [mul_comm, ← Complex.ofReal_pow, Complex.sq_norm]
  exact Complex.mul_conj _

def moment (f : V → ℂ) (l : Dual V) : ℂ := ∑ x, (‖f x‖ : ℂ)^2 * signF (l x)

lemma corr_of_sym {f : V → ℂ} {u : V} {l k : Dual V} {c : ℂ}
    (hc : ∀ x, f (x+u) = c * signF (k x) * f x) :
    corr f u l = c * moment f (k+l) := by
  unfold corr moment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hc, ← star_prod, LinearMap.add_apply, sign_add]
  ring

lemma AffinePhase.const_char {f : V → ℂ} (hf : AffinePhase f) {x y : V}
    (hx : f x ≠ 0) (hy : f y ≠ 0) {l : Dual V} (hm : moment f l ≠ 0) :
    signF (l x) = signF (l y) := by
  have he : x + (x+y) = y := by rw [← add_assoc, double_zero, zero_add]
  obtain ⟨k,hk⟩ := hf x (x+y) hx (by rwa [he])
  have hs : moment f l * signF (l (x+y)) = moment f l := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (x+y))
      (fun z => (‖f z‖ : ℂ)^2 * signF (l z)))
    unfold moment
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by
      simp only [Equiv.coe_addRight, sym_norm hk, map_add, sign_add, mul_assoc]
  have hs' : signF (l (x+y)) = 1 := mul_left_cancel₀ hm (hs.trans (mul_one _).symm)
  rw [map_add, sign_add] at hs'
  exact mul_right_cancel₀ (sign_nonzero (l y)) (hs'.trans (sign_sq _).symm)

lemma AffinePhase.flat {f : V → ℂ} (hf : AffinePhase f) : Flat f := by
  intro u l h
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h0 := left_ne_zero_of_mul hx
  have hx' : f x ≠ 0 := star_ne_zero.mp (left_ne_zero_of_mul h0)
  obtain ⟨k,c,hc,hf'⟩ := hf x u hx' (right_ne_zero_of_mul h0)
  rw [corr_of_sym hf'] at h
  have hm := right_ne_zero_of_mul h
  refine ⟨c * signF ((k+l) x), mul_ne_zero hc (sign_nonzero _), fun y => ?_⟩
  rw [hf' y]
  by_cases hy : f y = 0
  · simp [hy]
  rw [hf.const_char hx' hy hm, LinearMap.add_apply, sign_add, ← mul_assoc c (signF (k y)),
    mul_assoc (c * signF (k y)) (signF (l y)), sign_sq, mul_one]


variable [Fintype W]
lemma corr_partial (f : V × W → ℂ) (v : V) (l : Dual V) :
    corr (fun x => ∑ y, f (x,y)) v l = ∑ u, corr f (v,u) (cat l 0) := by
  unfold corr
  simp only [Fintype.sum_prod_type, Prod.mk_add_mk, cat_apply, LinearMap.zero_apply, add_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset V))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_comm (f := fun u y =>
    star (f (x,y)) * f (x+v,y+u) * signF (l x))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact congrArg (fun t => star (f (x,y)) * t * signF (l x))
    (Equiv.sum_comp (Equiv.addLeft y) (fun w => f (x+v,w))).symm

lemma AffinePhase.partial {f : V × W → ℂ} (hf : AffinePhase f) :
    AffinePhase (fun x => ∑ y, f (x,y)) := by
  apply Flat.affine
  intro v l h
  rw [corr_partial] at h
  obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c,hc,he⟩ := hf.flat (v,u) _ hu
  refine ⟨c,hc,fun x => ?_⟩
  dsimp only
  refine Eq.trans (Equiv.sum_comp (Equiv.addRight u) (fun y => f (x+v,y))).symm ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by simpa using he (x,y)

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical ComplexConjugate
namespace ApproxStabilizerRank.PlaneProof

variable {V W U H : Type}
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable [AddCommGroup U] [Module F U] [AddCommGroup H] [Module F H]
variable [Fintype V] [Fintype W] [Fintype U] [Fintype H]

def mass (f : V → ℂ) : ℝ := ∑ x, ‖f x‖^2

lemma mass_pos {f : V → ℂ} (hf : f ≠ 0) : 0 < mass f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ x, pow_pos (norm_pos_iff.mpr hx) _⟩

lemma parseval (p : H →ₗ[F] Dual V) (hp : ∀ x : V, x ≠ 0 → ∃ a, p a x = 1)
    (f : V → ℂ) :
    (∑ i : H, ‖∑ x, f x * signF (p i x)‖ ^ 2) = Fintype.card H * mass f := by
  apply Complex.ofReal_injective
  unfold mass
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow,
    ← star_prod, star_sum, star_mul, sign_star]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  have hl (y : V) (i : H) :
      signF (p i x) * star (f x) * (f y * signF (p i y)) =
        star (f x) * f y * signF (p i (x+y)) := by
    rw [map_add, sign_add]; ring
  simp_rw [hl, ← Finset.mul_sum, sign_orthogonal' p (map_add p) hp]
  have hx (y : V) : x + y = 0 ↔ y = x :=
    ⟨fun he => add_left_cancel (he.trans (double_zero x).symm),
      fun e => e ▸ double_zero _⟩
  simp [hx, mul_ite, mul_comm]

def symSpace (p : H →ₗ[F] Dual (V × W)) (f : V × W → ℂ) : Submodule F (V × H) where
  carrier := {z | Symmetry f (z.1,0) (p z.2)}
  add_mem' := by
    intro a b ha hb
    change Symmetry f (a.1 + b.1, 0) (p (a.2 + b.2))
    rw [map_add]
    simpa using Symmetry.add (show Symmetry f (a.1,0) (p a.2) from ha)
      (show Symmetry f (b.1,0) (p b.2) from hb)
  zero_mem' := by
    change Symmetry f 0 (p 0)
    rw [map_zero]
    exact Symmetry.zero _
  smul_mem' := by
    intro k a ha
    rcases two_cases k with rfl|rfl
    · rw [zero_smul]
      change Symmetry f 0 (p 0)
      rw [map_zero]
      exact Symmetry.zero _
    · rw [one_smul]
      exact ha

lemma corr_sq {f : V → ℂ} (hf : f ≠ 0) {u : V} {l : Dual V}
    (h : Symmetry f u l) : ‖corr f u l‖^2 = (mass f)^2 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  obtain ⟨c,_,hc⟩ := h
  have he : moment f (l+l) = (mass f : ℂ) := by
    simp [double_zero, moment, mass]
  rw [corr_of_sym hc, he, norm_mul, phase_norm hx hc, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mass_pos hf)]


lemma corr_count (p : H →ₗ[F] Dual (V × W)) {f : V × W → ℂ} (hf : f ≠ 0)
    (hs : AffinePhase f) :
    (∑ i : V × H, ‖corr f (i.1,0) (p i.2)‖^2) =
      Fintype.card (symSpace p f) * (mass f)^2 := by
  have h (i : V × H) : ‖corr f (i.1,0) (p i.2)‖^2 =
      (if i ∈ symSpace p f then (1:ℝ) else 0) * (mass f)^2 := by
    split_ifs with hm
    · rw [one_mul]
      exact corr_sq hf hm
    · have hx : corr f (i.1,0) (p i.2) = 0 :=
        by_contra fun he => hm (hs.flat _ _ he)
      simp [hx]
  simp_rw [h]
  rw [← Finset.sum_mul, Finset.sum_boole, Fintype.card_subtype]

lemma fiber_mass (f : V × W → ℂ) :
    (∑ u : V, mass (fun z : V × W => star (f z) * f (z+(u,0)))) =
      ∑ y : W, (mass (fun x => f (x,y)))^2 := by
  unfold mass
  simp only [Fintype.sum_prod_type_right, Prod.mk_add_mk, add_zero, norm_mul,
    norm_star, mul_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm, pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (fun t => ‖f (x,y)‖ ^ 2 * t)
    (Equiv.sum_comp (Equiv.addLeft x) fun z => ‖f (z,y)‖^2)

lemma many_checks (p : H →ₗ[F] Dual (V × W))
    (hp : ∀ x : V × W, x ≠ 0 → ∃ a, p a x = 1)
    (hc : Fintype.card H = Fintype.card V * Fintype.card W)
    {f : V × W → ℂ} (hf : f ≠ 0) (hs : AffinePhase f) :
    Fintype.card V ≤ Fintype.card (symSpace p f) := by
  have h := corr_count p hf hs
  rw [Fintype.sum_prod_type] at h
  have hl (u : V) :
      (∑ j, ‖corr f (u,0) (p j)‖^2) =
        Fintype.card H * mass (fun z : V × W => star (f z) * f (z+(u,0))) :=
    parseval p hp _
  simp_rw [hl] at h
  rw [← Finset.mul_sum, fiber_mass, hc, Nat.cast_mul, mul_assoc] at h
  have hcs : (mass f)^2 ≤ Fintype.card W * ∑ y, (mass (fun x => f (x,y)))^2 := by
    simpa only [mass, Finset.card_univ, Fintype.sum_prod_type_right]
      using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun y => mass (fun x => f (x,y))))
  have he := mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg (Fintype.card V))
  rw [h] at he
  exact_mod_cast le_of_mul_le_mul_right he (pow_pos (mass_pos hf) 2)

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical ComplexConjugate
open Matrix StabilizerRank
namespace ApproxStabilizerRank.PlaneProof

abbrev E (I : Type) := I → F
abbrev Word (n : ℕ) := E (Fin n)

variable {I J : Type} [Fintype I] [Fintype J]
variable {n : ℕ}

def dotF (x : E I) : Dual (E I) where
  toFun y := ∑ i, x i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a y := by simp [Finset.mul_sum, mul_left_comm]

lemma dot_def (x y : E I) : dotF x y = ∑ i, x i * y i := rfl
lemma dot_comm (x y : E I) : dotF x y = dotF y x := by simp [dot_def, mul_comm]
@[simp] lemma dot_zero : dotF (0 : E I) = 0 := by ext; simp [dot_def]
@[simp] lemma dot_add (x y : E I) : dotF (x+y) = dotF x + dotF y := by
  apply LinearMap.ext
  intro z
  rw [dot_comm, map_add, dot_comm z x, dot_comm z y, LinearMap.add_apply]

def dotLin : E I →ₗ[F] Dual (E I) where
  toFun := dotF
  map_add' := dot_add
  map_smul' a x := by rcases two_cases a with rfl|rfl <;> simp

def singleF (i : I) : E I := fun j => if i = j then 1 else 0

@[simp] lemma dot_single (x : E I) (i : I) : dotF (singleF i) x = x i := by
  simp [dot_def, singleF, ite_mul]

lemma dot_injective : Function.Injective (dotF (I := I)) := by
  intro a b h
  funext i
  rw [← dot_single a i, ← dot_single b i, dot_comm, h, dot_comm]

lemma dot_surjective (l : Dual (E I)) : ∃ y, l = dotF y := by
  refine ⟨fun i => l (singleF i), ?_⟩
  apply LinearMap.ext
  intro x
  have he : ∑ i, x i • singleF i = x := by
    funext j
    simp [Finset.sum_apply, singleF, mul_ite]
  conv_lhs => rw [← he]
  simp [dot_def, map_sum, mul_comm]

lemma word_card (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word,E,F,Fintype.card_fun,ZMod.card]

def asBool : F ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by rcases two_cases x with rfl|rfl <;> simp
  right_inv b := by cases b <;> simp

def asBits (n : ℕ) : Word n ≃ Bits n := Equiv.arrowCongr (Equiv.refl _) asBool

@[simp] lemma asBits_apply (x : Word n) (i : Fin n) : asBits n x i = asBool (x i) := rfl
@[simp] lemma asBool_zero : asBool 0 = false := by decide
@[simp] lemma asBool_one : asBool 1 = true := by decide
lemma asBool_add (x y : F) : asBool (x+y) = xor (asBool x) (asBool y) := by
  revert x y
  decide
lemma asBits_add (x y : Word n) :
    asBits n (x+y) = (fun i => xor (asBits n x i) (asBits n y i)) :=
  funext fun i => asBool_add _ _

lemma sign_sum (g : I → F) : signF (∑ i, g i) = ∏ i, signF (g i) := by
  suffices h : ∀ s : Finset I, signF (∑ i ∈ s, g i) = ∏ i ∈ s, signF (g i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, sign_add, ih, Finset.prod_insert hi]

lemma pauli_sign (b x : Word n) :
    (-1 : ℂ) ^ (Finset.univ.filter (fun i => asBits n b i && asBits n x i)).card =
      signF (dotF b x) := by
  rw [← Finset.prod_const, Finset.prod_filter, dot_def, sign_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases two_cases (b i) with h|h <;> rcases two_cases (x i) with hx|hx <;> simp [h,hx]

lemma pauli_move (s : QState n) (a b x : Word n) :
    (pauliMatrix (asBits n a) (asBits n b) *ᵥ s) (asBits n (x+a)) =
      signF (dotF b x) * s (asBits n x) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (asBits n)]
  simp only [pauliMatrix, Matrix.of_apply, ← asBits_add, Equiv.apply_eq_iff_eq, add_comm a,
    add_left_inj, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, pauli_sign]


lemma cliff_pullback {U : Sq (Bits n)} (hu : IsCliffordUnitary U) (a b : Bits n) :
    star U * pauliMatrix a b * U ∈ pauliGroupSet n := by
  have hf : (pauliGroupSet n).Finite := by
    apply (Set.finite_range (fun t : Fin 4 × Bits n × Bits n =>
      Complex.I ^ t.1.val • pauliMatrix t.2.1 t.2.2)).subset
    rintro _ ⟨d,x,z,rfl⟩
    exact ⟨(d,x,z),rfl⟩
  let f : Sq (Bits n) → Sq (Bits n) := fun P => U * P * star U
  have he (Q : Sq (Bits n)) : star U * f Q * U = Q := by
    unfold f
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hu.1,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hu.1, Matrix.mul_one]
  have hb : Set.BijOn f (pauliGroupSet n) (pauliGroupSet n) := by
    apply (hf.injOn_iff_bijOn_of_mapsTo (fun Q hQ => hu.2 Q hQ)).mp
    intro Q _ R _ h
    exact (he Q).symm.trans ((congrArg (fun X => star U * X * U) h).trans (he R))
  have ha : pauliMatrix a b ∈ pauliGroupSet n := ⟨0,a,b,by simp⟩
  obtain ⟨Q, hQ, h⟩ := hb.surjOn ha
  rwa [← h, he]

lemma eigen_of_stab {s : QState n} (hs : IsStabilizerState s) (a b : Bits n)
    (h : star s ⬝ᵥ (pauliMatrix a b *ᵥ s) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ pauliMatrix a b *ᵥ s = c • s := by
  obtain ⟨U,hu,rfl⟩ := hs
  obtain ⟨c,w,z,he⟩ := cliff_pullback hu a b
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose, he] at h
  have hw : w = (fun _ => false) := by
    by_contra hn
    have hn' := Ne.symm hn
    apply h
    simp [dotProduct, Matrix.mulVec, zeroState, ite_mul, mul_ite, apply_ite star,
      pauliMatrix, hn', hn]
  refine ⟨Complex.I ^ c.val, pow_ne_zero _ Complex.I_ne_zero, ?_⟩
  have hid : (star U * pauliMatrix a b * U) *ᵥ zeroState n =
      Complex.I ^ c.val • zeroState n := by
    rw [he, Matrix.smul_mulVec, hw]
    congr 1
    funext x
    simp [Matrix.mulVec, dotProduct, zeroState, mul_ite, pauliMatrix]
  have he' := congrArg (fun u => U *ᵥ u) hid
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hu.1, Matrix.one_mul,
    ← Matrix.mulVec_mulVec] at he'
  exact he'

lemma stab_affine {s : QState n} (hs : IsStabilizerState s) :
    AffinePhase (fun x => s (asBits n x)) := by
  apply Flat.affine
  intro a l h
  obtain ⟨b,rfl⟩ := dot_surjective l
  have he : star s ⬝ᵥ (pauliMatrix (asBits n a) (asBits n b) *ᵥ s) =
      star (corr (fun x => s (asBits n x)) a (dotF b)) := by
    rw [dotProduct, ← Equiv.sum_comp (asBits n), ← Equiv.sum_comp (Equiv.addRight a),
      corr, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, Pi.star_apply, pauli_move, star_mul, sign_star, star_star]
    ring
  obtain ⟨c,hc,hc'⟩ := eigen_of_stab hs _ _ (he ▸ star_ne_zero.mpr h)
  refine ⟨c⁻¹, inv_ne_zero hc, fun x => ?_⟩
  have hh := congrFun hc' (asBits n (x+a))
  rw [pauli_move, Pi.smul_apply, smul_eq_mul] at hh
  dsimp only
  rw [mul_assoc, hh, inv_mul_cancel_left₀ hc]


section Operators
variable {V G : Type} [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup G] [Module F G]

def weyl (a : V) (l : Dual V) (c : ℂ) : Sq V :=
  Matrix.of fun x y => if x+a = y then c * signF (l x) else 0

lemma weyl_apply (a : V) (l : Dual V) (c : ℂ) (x y : V) :
    weyl a l c x y = if x+a = y then c * signF (l x) else 0 := rfl

lemma weyl_act {W : Type} [Fintype W] [AddCommGroup W] [Module F W]
    (a : V) (l : Dual V) (c : ℂ) (b : W) (m : Dual W) (d : ℂ) (M : Mat V W)
    (x : V) (y : W) :
    act (weyl a l c) (weyl b m d) M x y =
      c * signF (l x) * M (x+a) (y+b) * (d * signF (m y)) := by
  simp [act, Matrix.mul_apply, weyl_apply, ite_mul, mul_ite]

lemma weyl_mul (a b : V) (l m : Dual V) (c d : ℂ) :
    weyl a l c * weyl b m d = weyl (a+b) (l+m) (c*d*signF (m a)) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [weyl_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [add_assoc, map_add, LinearMap.add_apply, sign_add]
  split <;> ring

lemma weyl_scale (a : V) (l : Dual V) (c d : ℂ) :
    c • weyl a l d = weyl a l (c*d) := by
  ext x y
  simp [weyl_apply, mul_ite, mul_assoc]

lemma weyl_trade (a : V) (l : Dual V) (c d : ℂ) (hd : d ≠ 0) :
    ∃ z : ℂ, weyl a l c = z • weyl a l d :=
  ⟨c/d, by rw [weyl_scale, div_mul_cancel₀ _ hd]⟩

lemma weyl_one [DecidableEq V] : weyl (0 : V) 0 1 = 1 := by
  ext x y
  simp [weyl_apply, Matrix.one_apply]

lemma weyl_sq [DecidableEq V] (a : V) (l : Dual V) (c : ℂ)
    (hc : c*c = signF (l a)) : weyl a l c * weyl a l c = 1 := by
  rw [weyl_mul, double_zero, double_zero, hc, sign_sq, weyl_one]

lemma weyl_swap (a b : V) (l m : Dual V) (c d : ℂ) :
    weyl b m d * weyl a l c = signF (l b + m a) • (weyl a l c * weyl b m d) := by
  rw [weyl_mul, weyl_mul, weyl_scale, add_comm b, add_comm m, sign_add]
  congr 1
  linear_combination -c * d * signF (l b) * (sign_sq (m a))

lemma weyl_trace (a : V) (l : Dual V) (c : ℂ) (h : a ≠ 0 ∨ l ≠ 0) :
    (weyl a l c).trace = 0 := by
  by_cases ha : a = 0
  · simp only [Matrix.trace, Matrix.diag_apply, weyl_apply, ha, add_zero, if_true,
      ← Finset.mul_sum, sign_orthogonal _ (h.resolve_left (not_not.mpr ha)), mul_zero]
  · simp [Matrix.trace, weyl_apply, ha]

lemma pauliRep_of_weyl [DecidableEq V] {s : Form G}
    (a : G → V) (l : G → Dual V) (c : G → ℂ)
    (ha : ∀ g h, a (g+h) = a g + a h) (hl : ∀ g h, l (g+h) = l g + l h)
    (hz : c 0 = 1) (hsq : ∀ g, c g * c g = signF (l g (a g)))
    (hc : ∀ g h, l g (a h) + l h (a g) = s.b g h) :
    PauliRep s (fun g => weyl (a g) (l g) (c g)) := by
  constructor
  · have h0 : a 0 = 0 := by simpa using (ha 0 0).symm
    have h1 : l 0 = 0 := by simpa using (hl 0 0).symm
    rw [h0,h1,hz,weyl_one]
  · exact fun g => weyl_sq _ _ _ (hsq g)
  · intro g h
    rw [weyl_mul, ha, hl]
    exact weyl_trade _ _ _ _ (left_ne_zero_of_mul ((hsq _).trans_ne (sign_nonzero _)))
  · intro g h
    rw [weyl_swap, hc]

end Operators
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open Matrix
open scoped BigOperators Classical ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor

namespace ApproxStabilizerRank.PlaneProof

variable {H I : Type} [Fintype H] [Fintype I]

abbrev Labels (I : Type) := E I × E I
abbrev Input (H I : Type) := E H × Labels I

def bell (z : Labels I) (x y : E I) : ℂ :=
  if x + z.1 = y then signF (dotF z.2 x) else 0

def slices (f : Input H I → ℂ) (z : Labels I) : Mat (E H × E I) (E I) :=
  Matrix.of fun x y => f (x.1,z) * bell z x.2 y

def pairing (H I : Type) [Fintype H] [Fintype I] :
    Input H I →ₗ[F] Dual (Input H I) where
  toFun v := cat (dotF v.1) (cat (dotF v.2.1) (dotF v.2.2))
  map_add' v u := by
    apply LinearMap.ext
    intro x
    simp
    abel
  map_smul' k v := by
    rcases two_cases k with rfl|rfl
    · simp
      apply LinearMap.ext
      simp
    · simp

lemma pair_apply (v x : Input H I) :
    pairing H I v x = dotF v.1 x.1 + (dotF v.2.1 x.2.1 + dotF v.2.2 x.2.2) := rfl

lemma pair_inj {z : Input H I} (h : ∀ w, pairing H I z w = 0) : z = 0 := by
  have hv (i : H) := h (singleF i,0,0)
  have hu (i : I) := h (0,singleF i,0)
  have hw (i : I) := h (0,0,singleF i)
  apply Prod.ext
  · funext i
    simpa [pair_apply,dot_comm z.1] using hv i
  apply Prod.ext
  · funext i
    simpa [pair_apply,dot_comm z.2.1] using hu i
  · funext i
    simpa [pair_apply,dot_comm z.2.2] using hw i

lemma pair_separate (z : Input H I) (h : z ≠ 0) :
    ∃ a, pairing H I a z = 1 := by
  by_contra! hn
  apply h
  refine pair_inj fun w => ?_
  have he : pairing H I z w = pairing H I w z := by
    simp only [pair_apply]
    rw [dot_comm z.1, dot_comm z.2.1, dot_comm z.2.2]
  exact he.trans ((two_cases _).resolve_right (hn w))

def iph (t : F) : ℂ := Complex.I ^ t.val
@[simp] lemma iph_zero : iph 0 = 1 := by simp [iph]
@[simp] lemma iph_ne (t : F) : iph t ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
lemma iph_sq (t : F) : iph t * iph t = signF t := by
  rcases two_cases t with rfl|rfl <;> simp [iph, show (1 : F).val = 1 by decide]

namespace Bell
variable (f : Input H I → ℂ)
abbrev Checks := ↥(symSpace (pairing H I) f)
variable {f}
def ctrl (g : Checks f) := g.val.1
def modC (g : Checks f) := g.val.2.1
def phase (g : Checks f) := g.val.2.2.1
def shift (g : Checks f) := g.val.2.2.2

lemma checked (g : Checks f) : Symmetry f (ctrl g,0) (pairing H I g.val.2) := g.property

def amp (g : Checks f) := (checked g).choose

lemma amp_ne (g : Checks f) : amp g ≠ 0 := (checked g).choose_spec.1

lemma rule (g : Checks f) (w : Input H I) :
    f (w + (ctrl g,0)) = amp g * signF (pairing H I g.val.2 w) * f w :=
  (checked g).choose_spec.2 _

lemma rule' (g : Checks f) (a : E H) (u v : E I) :
    f (a+ctrl g,u,v) = amp g * signF (dotF (modC g) a) *
      signF (dotF (phase g) u) * signF (dotF (shift g) v) * f (a,u,v) := by
  simpa [pair_apply, sign_add, modC, phase, shift, mul_assoc] using rule g (a,u,v)

lemma amp_zero (hf : f ≠ 0) : amp (0 : Checks f) = 1 := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hf
  have h := rule (0 : Checks f) w
  change f (w + (0,0)) = amp (0 : Checks f) * signF (pairing H I 0 w) * f w at h
  rw [show ((0,0) : Input H I) = 0 from rfl, add_zero, map_zero, LinearMap.zero_apply,
    sign_zero, mul_one] at h
  exact mul_right_cancel₀ hw (h.symm.trans (one_mul _).symm)

lemma amp_square (hf : f ≠ 0) (g : Checks f) :
    amp g * amp g = signF (dotF (modC g) (ctrl g)) := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hf
  have h := rule g (w+(ctrl g,0))
  rw [add_assoc, double_zero, add_zero, rule g w, map_add, sign_add] at h
  have h' : 1 = amp g * amp g * signF (dotF (modC g) (ctrl g)) := by
    refine mul_right_cancel₀ hw ?_
    rw [one_mul]
    refine h.trans ?_
    rw [show pairing H I g.val.2 (ctrl g,0) = dotF (modC g) (ctrl g) by
      simp [pair_apply,modC]]
    linear_combination amp g ^ 2 * signF (dotF (modC g) (ctrl g)) * f w *
      (sign_sq (pairing H I g.val.2 w))
  exact mul_right_cancel₀ (sign_nonzero _) (h'.symm.trans (sign_sq _).symm)


lemma orth (hf : f ≠ 0) (g h : Checks f) :
    dotF (modC g) (ctrl h) = dotF (modC h) (ctrl g) := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hf
  let e (g h : Checks f) := amp g * amp h * signF (pairing H I g.val.2 w) *
    signF (pairing H I h.val.2 w) * f w
  have he (g h : Checks f) :
      f (w + (ctrl g,0) + (ctrl h,0)) = e g h * signF (dotF (modC h) (ctrl g)) := by
    rw [rule h, rule g, map_add, sign_add]
    have hh : pairing H I h.val.2 (ctrl g,0) = dotF (modC h) (ctrl g) := by
      simp [pair_apply,modC]
    rw [hh]
    unfold e
    ring
  have hc : e h g = e g h := by unfold e; ring
  have hn : e g h ≠ 0 := by
    change f w ≠ 0 at hw
    simp [e,amp_ne,hw]
  have hl := he h g
  rw [add_right_comm, he, hc] at hl
  have ht := mul_left_cancel₀ hn hl
  generalize dotF (modC h) (ctrl g) = a, dotF (modC g) (ctrl h) = b at ht ⊢
  rcases two_cases a with rfl|rfl <;> rcases two_cases b with rfl|rfl <;> first | rfl | (exfalso; norm_num at ht)

def form (f : Input H I → ℂ) : Form (Checks f) where
  b g :=
    { toFun := fun h => dotF (phase g) (shift h) + dotF (phase h) (shift g)
      map_add' := by
        intro h k
        change dotF _ (shift h + shift k) + dotF (phase h + phase k) _ = _
        rw [map_add, dot_add, LinearMap.add_apply]
        abel
      map_smul' := by
        intro a h
        rcases two_cases a with rfl|rfl
        · rw [zero_smul, RingHom.id_apply, zero_smul]
          change dotF _ 0 + dotF 0 _ = 0
          simp
        · rw [one_smul, RingHom.id_apply, one_smul] }
  alt := fun g => double_zero (dotF (phase g) (shift g))
  sym := fun g h => add_comm (dotF (phase g) (shift h)) _

def d (g : Checks f) := iph (dotF (phase g) (shift g))
def e (g : Checks f) := (amp g * d g)⁻¹
lemma d_ne (g : Checks f) : d g ≠ 0 := iph_ne _
lemma e_id (g : Checks f) : e g * d g * amp g = 1 := by
  rw [mul_assoc, mul_comm (d g), e, inv_mul_cancel₀ (mul_ne_zero (amp_ne _) (d_ne _))]
lemma d_zero : d (0 : Checks f) = 1 := by
  change iph (dotF (0 : E I) 0) = 1
  simp

def P (g : Checks f) : Sq (E H × E I) :=
  weyl (ctrl g, shift g) (cat (dotF (modC g)) (dotF (phase g))) (e g)

def Q (g : Checks f) : Sq (E I) :=
  weyl (shift g) (dotF (phase g)) (d g)

lemma repQ : PauliRep (form f) (Q (f:=f)) := by
  refine pauliRep_of_weyl shift (fun g => dotF (phase g)) d
    (fun _ _ => rfl) (fun _ _ => dot_add _ _) d_zero (fun _ => iph_sq _) (fun _ _ => rfl)

lemma repP (hf : f ≠ 0) : PauliRep (form f) (P (f:=f)) := by
  refine pauliRep_of_weyl (fun g => (ctrl g, shift g))
    (fun g => cat (dotF (modC g)) (dotF (phase g))) e (fun _ _ => rfl) ?_ ?_ ?_ ?_
  · intro g h
    apply LinearMap.ext
    intro x
    change cat (dotF (modC g + modC h)) (dotF (phase g + phase h)) x = _
    simp
    abel
  · simp [e, amp_zero hf, d_zero]
  · intro g
    rw [e, ← mul_inv, mul_mul_mul_comm, amp_square hf, d, iph_sq, cat_apply, sign_add]
    exact (inv_eq_of_mul_eq_one_right (by rw [mul_mul_mul_comm,sign_sq,sign_sq,one_mul]))
  · intro g h
    rw [cat_apply, cat_apply, add_add_add_comm, orth hf g h, double_zero, zero_add]
    rfl


lemma regP : Regular (P (f:=f)) := by
  intro g hg
  unfold P
  apply weyl_trace
  by_contra! he
  apply hg
  apply Subtype.ext
  have hx : ctrl g = 0 := congrArg Prod.fst he.1
  have hs : shift g = 0 := congrArg Prod.snd he.1
  have ht : phase g = 0 := by
    funext i
    have h := DFunLike.congr_fun he.2 (0,singleF i)
    simpa [dot_comm (phase g)] using h
  have hm : modC g = 0 := by
    funext i
    have h := DFunLike.congr_fun he.2 (singleF i,0)
    simpa [dot_comm (modC g)] using h
  exact Prod.ext hx (Prod.ext hm (Prod.ext ht hs))

lemma regQ : AlmostRegular (Q (f:=f)) := by
  intro g
  by_cases hs : shift g = 0
  · by_cases ht : phase g = 0
    · left
      unfold Q d
      rw [hs,ht,dot_zero,LinearMap.zero_apply,iph_zero,weyl_one]
    · exact Or.inr (weyl_trace _ _ _ (Or.inr (fun h => ht (dot_injective (h.trans dot_zero.symm)))))
  · exact Or.inr (weyl_trace _ _ _ (Or.inl hs))

lemma bell_translate (t s : E I) (z : Labels I) (x y : E I) :
    signF (dotF t x) * signF (dotF t y) * bell z (x+s) (y+s) =
      signF (dotF t z.1) * signF (dotF s z.2) * bell z x y := by
  unfold bell
  simp only [add_right_comm x s z.1, add_left_inj]
  split_ifs with h
  · subst y
    rw [map_add, map_add, sign_add, sign_add, dot_comm z.2 s, ← mul_assoc (signF _) (signF _), sign_sq, one_mul]
    ring
  · simp

lemma invariant (g : Checks f) (z : Labels I) :
    act (P g) (Q g) (slices f z) = slices f z := by
  ext ⟨a,x⟩ y
  obtain ⟨u,v⟩ := z
  unfold P Q
  rw [weyl_act, cat_apply, sign_add]
  simp only [Prod.mk_add_mk, slices, Matrix.of_apply]
  rw [rule' g a u v]
  let L := signF (dotF (modC g) a)
  let R := signF (dotF (phase g) u) * signF (dotF (shift g) v)
  let A := signF (dotF (phase g) x)
  let B := signF (dotF (phase g) y)
  have hb : A * B * bell (u,v) (x+shift g) (y+shift g) = R * bell (u,v) x y :=
    bell_translate _ _ _ _ _
  have hl : L*L = 1 := sign_sq _
  have hr : R*R = 1 := by unfold R; rw [mul_mul_mul_comm,sign_sq,sign_sq,one_mul]
  calc
    _ = e g * d g * amp g * (L * L) * R *
        (A * B * bell (u,v) (x+shift g) (y+shift g)) * f (a,u,v) := by
      unfold L R A B
      ring
    _ = _ := by rw [hb, hl, e_id, one_mul, one_mul, ← mul_assoc, hr, one_mul, mul_comm]

end Bell

theorem price_bell {a b c : Plane} {r : ℝ} (h : Triangle a b c r)
    {f : Input H I → ℂ} (hf : AffinePhase f) :
    TP (face a b c (E H × E I) (E I) (Labels I)) (entries (slices f))
      (2 * bits (E I) + r * bits (E H)) := by
  by_cases hz : f = 0
  · refine (TP.zero _ _).congr ?_
    intro x
    simp [hz, entries, slices]
  have hm := many_checks (pairing H I) pair_separate (Fintype.card_prod ..) hz hf
  have hc : bits (E H) ≤ bits (Bell.Checks f) := by
    rw [bits_eq, bits_eq]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hm)
  have hk := price_by_checks (Z := Labels I) h _ rfl (Bell.repP hz) Bell.repQ
    Bell.regP Bell.regQ (Bell.invariant (f:=f))
  refine hk.mono ?_
  rw [bits_prod]
  nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h.small)]

end ApproxStabilizerRank.PlaneProof
end

open StabilizerRank
open scoped BigOperators Matrix
noncomputable section

namespace MagicAverage

variable {n k N : ℕ}

abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ
lemma prod_eq_ite {ι α : Type} [Fintype ι] [DecidableEq α] (x y : ι → α) (f : ι → ℂ) :
    (∏ i, if x i = y i then f i else 0) = if x = y then ∏ i, f i else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [if_neg h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def bitP (a b x y : Bool) : ℂ :=
  if x = xor a y then (if b && y then -1 else 1) else 0

lemma pauli_prod (a b x y : Bits n) :
    pauliMatrix a b x y = ∏ i, bitP (a i) (b i) (x i) (y i) := by
  unfold bitP
  rw [prod_eq_ite x (fun i => xor (a i) (y i)) (fun i => if b i && y i then -1 else 1)]
  simp only [pauliMatrix, Matrix.of_apply, ← Finset.prod_filter, Finset.prod_const]

def ω : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / 4)

lemma ω_sq : ω ^ 2 = Complex.I := by
  unfold ω
  rw [sq, ← Complex.exp_add]
  convert Complex.exp_pi_div_two_mul_I using 2
  ring

lemma norm_ω : ‖ω‖ = 1 := by
  simp [ω, Complex.norm_exp, Complex.div_ofReal_re]

def bitT (x : Bool) : ℂ := (if x then ω else 1) / (Real.sqrt 2 : ℂ)

def T (n : ℕ) : QState n := fun x => ∏ i, bitT (x i)

def shift (b : Bits n) : Bits n ≃ Bits n where
  toFun x := fun i => xor (b i) (x i)
  invFun x := fun i => xor (b i) (x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma shift_twice (b x : Bits n) : shift b (shift b x) = x := (shift b).symm_apply_apply x

lemma shift_comm (b x : Bits n) : shift b x = shift x b := by
  funext i
  exact Bool.xor_comm _ _

lemma shift_eq (b x y : Bits n) : y = shift b x ↔ x = shift b y := by
  constructor <;> rintro rfl <;> exact (shift_twice _ _).symm

def w (b x : Bool) : ℂ := if b then (if x then ω else -Complex.I * ω) else 1

lemma norm_w (b x : Bool) : ‖w b x‖ = 1 := by
  cases b <;> cases x <;> simp [w, norm_ω]

lemma w_bitT (b x : Bool) : w b x * bitT (xor b x) = bitT x := by
  cases b <;> cases x <;> simp [w, bitT]
  rw [← mul_div_assoc, mul_assoc, ← sq, ω_sq, Complex.I_mul_I, neg_div, neg_neg, one_div]
  rw [div_eq_mul_inv]

def rotPow (b a z : Bool) : ℕ :=
  if b then (if a then 1 else 0) + (if z then 2 else 0) else 0

lemma w_pauli (b a z x y : Bool) :
    w b x * bitP a z (xor b x) y = Complex.I ^ rotPow b a z *
      (bitP a (xor z (b && a)) x (xor b y) * w b (xor b y)) := by
  cases b <;> cases a <;> cases z <;> cases x <;> cases y <;>
    norm_num [w, bitP, rotPow, pow_succ, ← mul_assoc, Complex.I_mul_I]

def weight (b x : Bits n) : ℂ := ∏ i, w (b i) (x i)

lemma norm_weight (b x : Bits n) : ‖weight b x‖ = 1 := by
  simp [weight, norm_prod, norm_w]

lemma weight_T (b x : Bits n) : weight b x * T n (shift b x) = T n x := by
  unfold weight T
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => w_bitT (b i) (x i))

def rot (b : Bits n) : Op n := Matrix.of fun x y =>
  if y = shift b x then weight b x else 0

lemma rot_mul (b : Bits n) (A : Op n) (x y : Bits n) :
    (rot b * A) x y = weight b x * A (shift b x) y := by
  simp [Matrix.mul_apply, rot, ite_mul]

lemma mul_rot (b : Bits n) (A : Op n) (x y : Bits n) :
    (A * rot b) x y = A x (shift b y) * weight b (shift b y) := by
  simp only [Matrix.mul_apply, rot, Matrix.of_apply, shift_eq b _ y, mul_ite, mul_zero]
  simp

lemma rot_vec (b : Bits n) (v : QState n) (x : Bits n) :
    (rot b *ᵥ v) x = weight b x * v (shift b x) := by
  simp [Matrix.mulVec, dotProduct, rot, ite_mul]

lemma rot_unitary (b : Bits n) : rot b * star (rot b) = 1 := by
  ext x y
  rw [rot_mul, Matrix.star_apply, Matrix.one_apply]
  change weight b x * star (if shift b x = shift b y then weight b y else 0) = _
  by_cases h : x = y
  · subst y
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_weight]
  · simp [h]

lemma cliff_rot (b : Bits n) : IsCliffordUnitary (rot b) := by
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr (rot_unitary b), ?_⟩
  rintro P ⟨c, a, z, rfl⟩
  let z' : Bits n := fun i => xor (z i) (b i && a i)
  let e := ∑ i, rotPow (b i) (a i) (z i)
  have h : rot b * pauliMatrix a z = Complex.I ^ e • (pauliMatrix a z' * rot b) := by
    ext x y
    rw [rot_mul, Matrix.smul_apply, smul_eq_mul, mul_rot, pauli_prod, pauli_prod]
    unfold weight e
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => w_pauli (b i) (a i) (z i) (x i) (y i))
  refine ⟨⟨(c.val + e) % 4, Nat.mod_lt _ (by decide)⟩, a, z', ?_⟩
  rw [Matrix.mul_smul, h, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
    rot_unitary, Matrix.mul_one, smul_smul, ← pow_add, Complex.I_pow_eq_pow_mod]


-- Rank bookkeeping with actual decompositions, including the zero vector.
def Dec (v : QState n) (r : ℕ) : Prop :=
  ∃ (c : Fin r → ℂ) (s : Fin r → QState n), (∀ j, IsStabilizerState (s j)) ∧
    ∀ x, v x = ∑ j, c j * s j x

lemma dec_index {ι : Type} [Fintype ι] (v : QState n) (c : ι → ℂ) (s : ι → QState n)
    (hs : ∀ j, IsStabilizerState (s j)) (he : ∀ x, v x = ∑ j, c j * s j x) :
    Dec v (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨c ∘ e, s ∘ e, fun j => hs _, fun x =>
    (he x).trans (e.sum_comp (fun i => c i * s i x)).symm⟩

lemma dec_rank (v : QState n) : Dec v (stabRank v) := by
  have h : Dec v (Fintype.card (Bits n)) := by
    apply dec_index v (fun b => v b / weight b b) (fun b => rot b *ᵥ zeroState n)
    · exact fun b => ⟨rot b, cliff_rot b, rfl⟩
    · intro x
      have hz (b : Bits n) : shift b x = (fun _ => false) ↔ x = b := by
        rw [eq_comm, shift_eq, show shift b (fun _ => false) = b by
          funext i; change xor (b i) false = _; simp]
      have hw : weight x x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_weight]; norm_num)
      simp only [rot_vec, zeroState, hz, mul_ite, mul_one, mul_zero]
      simp [hw]
  exact Nat.sInf_mem (s := {r : ℕ | Dec v r}) ⟨_, h⟩

lemma Dec.rank_le {v : QState n} {r : ℕ} (h : Dec v r) : stabRank v ≤ r :=
  Nat.sInf_le (s := {l : ℕ | Dec v l}) h

lemma Dec.scale {v : QState n} {r : ℕ} (h : Dec v r) (a : ℂ) :
    Dec (fun x => a * v x) r := by
  obtain ⟨c, s, hs, he⟩ := h
  refine ⟨fun j => a * c j, s, hs, fun x => ?_⟩
  simp only [he, Finset.mul_sum, mul_assoc]

lemma Dec.rotate {v : QState n} {r : ℕ} (h : Dec v r) (b : Bits n) :
    Dec (rot b *ᵥ v) r := by
  obtain ⟨c, s, hs, he⟩ := h
  refine ⟨c, fun j => rot b *ᵥ s j, ?_, ?_⟩
  · intro j
    obtain ⟨A, hA, hj⟩ := hs j
    refine ⟨rot b * A, ⟨mul_mem (cliff_rot b).1 hA.1, ?_⟩, ?_⟩
    · intro P hP
      have ht := (cliff_rot b).2 _ (hA.2 P hP)
      simpa only [star_mul, Matrix.mul_assoc] using ht
    · simp only [hj, Matrix.mulVec_mulVec]
  · intro x
    simp only [rot_vec, he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring


end MagicAverage
end

open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
open scoped Classical BigOperators

noncomputable section
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}

def gather (L : (Input H I × E J) →ₗ[F] Word n) (v : QState n) (z : Input H I) : ℂ :=
  ∑ w, v (asBits n (L (z,w)))

lemma bits_E (I : Type) [Fintype I] : bits (E I) = Fintype.card I := by
  rw [bits_eq]
  simp [E,F,Fintype.card_fun,ZMod.card,Real.logb_pow]

theorem price_gather (v : QState n) (L : (Input H I × E J) →ₗ[F] Word n)
    {a b c : Plane} {r : ℝ} (ht : Triangle a b c r) :
    TP (face a b c (E H × E I) (E I) (Labels I)) (entries (slices (gather L v)))
      (2 * (Fintype.card I : ℝ) + r * Fintype.card H + (1+r) * Real.logb 2 (stabRank v)) := by
  obtain ⟨d,u,hu,hv⟩ := MagicAverage.dec_rank v
  let B := face a b c (E H × E I) (E I) (Labels I)
  let V := fun k => entries (slices (fun z => d k * gather L (u k) z))
  have hp (k : Fin (stabRank v)) : TP B (V k) (2 * bits (E I) + r * bits (E H)) := by
    apply price_bell ht
    exact (((stab_affine (hu k)).pull L).partial).smul _
  have hm := TP.sum (face_width a b c (E H × E I) (E I) (Labels I)) hp
  rw [ht.width, bits_E, bits_E, bits_eq, Fintype.card_fin] at hm
  refine hm.congr ?_
  rintro ⟨⟨⟨i,x⟩,y⟩,z⟩
  simp only [V, entries, slices, Matrix.of_apply, gather, hv, ← Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (E J)))]
  simp only [Finset.mul_sum]

end ApproxStabilizerRank.PlaneProof
open ApproxStabilizerRank.PlaneProof

theorem solution
    (H I J : Type) [Fintype H] [Fintype I] [Fintype J]
    (n : ℕ) (v : QState n)
    (L : (((H → ZMod 2) × (I → ZMod 2) × (I → ZMod 2)) × (J → ZMod 2))
      →ₗ[ZMod 2] (Fin n → ZMod 2))
    (a b c : Plane) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hac : dist a c = 1) (hbc : dist b c = 1) (hab : dist a b = 2*r) :
    let A := (H → ZMod 2) × (I → ZMod 2)
    let B := I → ZMod 2
    let C := (I → ZMod 2) × (I → ZMod 2)
    let D := ((Layout.atom a A).prod (Layout.atom b B)).prod (Layout.atom c C)
    let T : (A × B) × C → ℂ := fun z =>
      (∑ w : J → ZMod 2, v (fun i => decide (L ((z.1.1.1,z.2),w) i = 1))) *
        (if z.1.1.2 + z.2.1 = z.1.2 then
          (-1 : ℂ) ^ (∑ i, z.2.2 i * z.1.1.2 i).val else 0)
    TP D T (2 * (Fintype.card I : ℝ) + r * Fintype.card H +
      (1+r) * Real.logb 2 (stabRank v)) := by
  exact price_gather v L (a := a) (b := b) (c := c) (r := r) ⟨hac,hbc,hab,hr,hr'⟩

end
