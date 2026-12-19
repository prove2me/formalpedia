-- Prove2me | solution 1 for MounirSy.PowerBasisLimits
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-19T14:34:15.223763+00:00
-- url     : https://prove2.me/submissions/82362440-2701-4c7c-a8be-ab72a4350107

/-
Limits for additive and difference bases in powers of finite abelian groups
Mounir Sy, 19 December 2026
Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

Li and Yip, arXiv:2509.24034, Section 5, Question 2.
See PowerBases.reps, Basis, minimum, nu, eta, additive_limit,
difference_limit and parity_limits. The limits are not evaluated here.
The three-layer construction is in Extension.triple and prime_square.
The correction for diagonal representations is in lift_basis.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

/-! # I. Ordered representations and complementary sets -/

open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases

/-- Sum mode is false and difference mode is true. -/
def pair {G : Type} [AddCommGroup G] (d : Bool) (a b : G) : G :=
  if d then a-b else a+b

abbrev V (G : Type) (n : ℕ) := Fin n → G

/-- The ordered representation function, including the diagonal. -/
def reps {G : Type} [AddCommGroup G] (d : Bool) (A : Finset G) (x : G) : ℕ := by
  classical
  exact ((A ×ˢ A).filter fun p => pair d p.1 p.2 = x).card

def Basis {G : Type} [AddCommGroup G] (d : Bool) (g : ℕ) (A : Finset G) : Prop :=
  ∀ x, g ≤ reps d A x

def minimum (d : Bool) (g : ℕ) (G : Type) [AddCommGroup G] : ℕ :=
  sInf {k : ℕ | ∃ A : Finset G, Basis d g A ∧ A.card=k}

/-- This normalization is used only as n tends to infinity. -/
def score (d : Bool) (g : ℕ) (G : Type) [AddCommGroup G] (n : ℕ) : ℝ :=
  (minimum d g (V G n) : ℝ) / Real.sqrt ((g:ℝ)*(Nat.card G:ℝ)^n)

/-- Pairwise complementary sets, one for each label. -/
def Family (d : Bool) (t : ℕ) (G : Type) [AddCommGroup G] : Prop :=
  ∃ S : Fin t → Finset G, (∀ i, (S i).card^2 ≤ Nat.card G) ∧
    ∀ i j, i ≠ j → ∀ x : G, ∃ a ∈ S i, ∃ b ∈ S j, pair d a b = x

/-- An extension presented by a (possibly nonadditive) choice of representatives.
Choose quotient digits first. The fibre target may depend on both choices. -/
def Extension (d : Bool) (G Q H : Type) [AddCommGroup G] [AddCommGroup Q]
    [AddCommGroup H] : Prop :=
  Nat.card G = Nat.card Q * Nat.card H ∧
    ∃ f : Q → H → G, ∀ x : G, ∃ q : Q, ∀ a b : Q, pair d a b = q →
      ∃ h : H, ∀ c e : H, pair d c e = h → pair d (f a c) (f b e) = x

variable {d : Bool} {t g n : ℕ} {G Q H : Type}
  [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]

lemma card_v (G : Type) (n : ℕ) : Nat.card (V G n) = Nat.card G ^ n := by
  rw [V,Nat.card_fun,Nat.card_fin]

def split (G : Type) [AddCommGroup G] (a b : ℕ) :
    V G (a+b) ≃+ V G a × V G b where
  toEquiv := (finSumFinEquiv.symm.arrowCongr (Equiv.refl G)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) G)
  map_add' _ _ := rfl

lemma map_pair (e : G ≃+ H) (d : Bool) (a b : G) :
    pair d (e a) (e b) = e (pair d a b) := by cases d <;> simp [pair]

lemma pair_prod (d : Bool) (a b : G × H) :
    pair d a b = (pair d a.1 b.1,pair d a.2 b.2) := by cases d <;> rfl

lemma pair_fun (d : Bool) (a b : V G n) (i : Fin n) :
    pair d a b i = pair d (a i) (b i) := by cases d <;> rfl

lemma Family.move (h : Family d t G) (e : G ≃+ H) : Family d t H := by
  classical
  obtain ⟨S,sz,ok⟩ := h
  refine ⟨fun i => (S i).image e,fun i => ?_,?_⟩
  · rw [← Nat.card_congr e.toEquiv]
    exact (Nat.pow_le_pow_left card_image_le 2).trans (sz i)
  · intro i j ne x
    obtain ⟨a,ha,b,hb,hp⟩ := ok i j ne (e.symm x)
    exact ⟨_,mem_image.mpr ⟨a,ha,rfl⟩,_,mem_image.mpr ⟨b,hb,rfl⟩,by
      rw [map_pair,hp,e.apply_symm_apply]⟩

lemma Family.prod (a : Family d t G) (b : Family d t H) : Family d t (G × H) := by
  obtain ⟨S,s,sh⟩ := a
  obtain ⟨T,u,th⟩ := b
  refine ⟨fun i => S i ×ˢ T i,fun i => ?_,?_⟩
  · rw [card_product,mul_pow,Nat.card_prod]
    exact Nat.mul_le_mul (s i) (u i)
  · intro i j ne x
    obtain ⟨a,ha,b,hb,e⟩ := sh i j ne x.1
    obtain ⟨c,hc,f,hf,q⟩ := th i j ne x.2
    exact ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,(b,f),mem_product.mpr ⟨hb,hf⟩,by
      rw [pair_prod]; exact Prod.ext e q⟩

lemma Family.join {a b : ℕ} (h : Family d t (V G a)) (k : Family d t (V G b)) :
    Family d t (V G (a+b)) := (h.prod k).move (split G a b).symm

end PowerBases
end

/-! # II. Extensions and three layers -/

open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases
variable {d : Bool} {t g n : ℕ} {G Q H : Type}
  [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]

lemma subgroup_extension (d : Bool) (N : AddSubgroup G) :
    Extension d G (G ⧸ N) N := by
  classical
  let π := QuotientAddGroup.mk' N
  let f : G ⧸ N → G := Function.surjInv (QuotientAddGroup.mk'_surjective N)
  have sec (a) : π (f a) = a := Function.surjInv_eq _ _
  refine ⟨N.card_eq_card_quotient_mul_card_addSubgroup,fun a c => f a + c.val,?_⟩
  intro x
  refine ⟨π x,?_⟩
  intro a b ab
  have hx : x - pair d (f a) (f b) ∈ N := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change π (x - pair d (f a) (f b)) = 0
    rw [map_sub]
    have h : π (pair d (f a) (f b)) = pair d a b := by
      cases d <;> simp [pair,map_add,map_sub,sec]
    rw [h,ab,sub_self]
  refine ⟨⟨_,hx⟩,?_⟩
  intro c e eq
  have hh : pair d c.val e.val = x-pair d (f a) (f b) := by
    have j := congrArg Subtype.val eq
    cases d <;> exact j
  have add : pair d (f a + c.val) (f b + e.val) =
      pair d (f a) (f b)+pair d c.val e.val := by
    cases d <;> simp only [pair,Bool.false_eq_true,if_false,if_true] <;> abel
  rw [add,hh,add_sub_cancel]

lemma Extension.power (h : Extension d G Q H) (r : ℕ) :
    Extension d (V G r) (V Q r) (V H r) := by
  obtain ⟨hc,f,hf⟩ := h
  refine ⟨by rw [card_v,card_v,card_v,hc,mul_pow],fun u v i => f (u i) (v i),?_⟩
  intro x
  choose q hq using fun i => hf (x i)
  refine ⟨q,?_⟩
  intro a b ab
  have sub (i) := hq i (a i) (b i) (by rw [← pair_fun,ab])
  choose z hz using sub
  refine ⟨z,?_⟩
  intro c e ce
  funext i
  rw [pair_fun]
  exact hz i _ _ (by rw [← pair_fun,ce])

lemma Extension.combine (h : Extension d G Q H)
    (u : Family d t Q) (v : Family d t H) : Family d t G := by
  classical
  obtain ⟨hc,f,hf⟩ := h
  obtain ⟨A,ca,ha⟩ := u
  obtain ⟨B,cb,hb⟩ := v
  refine ⟨fun i => (A i ×ˢ B i).image fun p => f p.1 p.2,fun i => ?_,?_⟩
  · refine (Nat.pow_le_pow_left card_image_le 2).trans ?_
    rw [card_product,mul_pow,hc]
    exact Nat.mul_le_mul (ca i) (cb i)
  · intro i j ne x
    obtain ⟨q,hq⟩ := hf x
    obtain ⟨a,a1,b,b1,ab⟩ := ha i j ne q
    obtain ⟨w,hw⟩ := hq a b ab
    obtain ⟨c,c1,e,e1,ce⟩ := hb i j ne w
    exact ⟨_,mem_image.mpr ⟨(a,c),mem_product.mpr ⟨a1,c1⟩,rfl⟩,
      _,mem_image.mpr ⟨(b,e),mem_product.mpr ⟨b1,e1⟩,rfl⟩,hw c e ce⟩

/-- The three layers are QQ, HQ, HH, in this order. The middle layer
uses a fibre in the first component and a quotient in the third. -/
theorem Extension.triple (h : Extension d G Q H)
    (u : Family d t (Q × Q)) (v : Family d t (H × Q)) (w : Family d t (H × H)) :
    Family d t (G × G × G) := by
  classical
  obtain ⟨hc,f,hf⟩ := h
  obtain ⟨A,ca,ha⟩ := u
  obtain ⟨B,cb,hb⟩ := v
  obtain ⟨C,cc,hh⟩ := w
  let pack (z : (Q × Q) × (H × Q) × (H × H)) :=
    (f z.1.1 z.2.1.1,f z.1.2 z.2.2.1,f z.2.1.2 z.2.2.2)
  refine ⟨fun i => (A i ×ˢ B i ×ˢ C i).image pack,fun i => ?_,?_⟩
  · refine (Nat.pow_le_pow_left card_image_le 2).trans ?_
    rw [card_product,card_product,mul_pow,mul_pow]
    refine (Nat.mul_le_mul (ca i) (Nat.mul_le_mul (cb i) (cc i))).trans_eq ?_
    simp only [Nat.card_prod,hc]
    ring
  · rintro i j ne ⟨x,y,z⟩
    obtain ⟨qx,ex⟩ := hf x
    obtain ⟨qy,ey⟩ := hf y
    obtain ⟨qz,ez⟩ := hf z
    obtain ⟨a,ax,b,bx,eab⟩ := ha i j ne (qx,qy)
    rw [pair_prod,Prod.mk.injEq] at eab
    obtain ⟨rx,fx⟩ := ex _ _ eab.1
    obtain ⟨ry,fy⟩ := ey _ _ eab.2
    obtain ⟨c,cx,e,ex',ece⟩ := hb i j ne (rx,qz)
    rw [pair_prod,Prod.mk.injEq] at ece
    obtain ⟨rz,fz⟩ := ez _ _ ece.2
    obtain ⟨l,lx,m,mx,elm⟩ := hh i j ne (ry,rz)
    rw [pair_prod,Prod.mk.injEq] at elm
    refine ⟨_,mem_image.mpr ⟨(a,c,l),mem_product.mpr ⟨ax,mem_product.mpr ⟨cx,lx⟩⟩,rfl⟩,
      _,mem_image.mpr ⟨(b,e,m),mem_product.mpr ⟨bx,mem_product.mpr ⟨ex',mx⟩⟩,rfl⟩,?_⟩
    rw [pair_prod,pair_prod]
    exact Prod.ext (fx _ _ ece.1) (Prod.ext (fy _ _ elm.1) (fz _ _ elm.2))

end PowerBases
end

/-! # III. Prime layers and square orders -/

open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases
variable {d : Bool} {t g n : ℕ} {G Q H : Type}
  [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]

/-- Finite-field lines of distinct slopes are complementary under both operations. -/
lemma lines (d : Bool) (K : Type) [Field K] [Finite K] (ht : t ≤ Nat.card K) :
    Family d t (K × K) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨f⟩ : Nonempty (Fin t ↪ K) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using ht)
  let L (i : Fin t) (x : K) := (x,f i*x)
  refine ⟨fun i => univ.image (L i),fun i => ?_,?_⟩
  · refine (Nat.pow_le_pow_left card_image_le 2).trans ?_
    rw [card_univ,Nat.card_prod,Nat.card_eq_fintype_card,sq]
  · rintro i j ne ⟨s,y⟩
    have h : f i - f j ≠ 0 := sub_ne_zero.mpr (f.injective.ne ne)
    let x := (y-f j*s)/(f i-f j)
    have eq : (f i-f j)*x = y-f j*s := mul_div_cancel₀ _ h
    cases d
    · refine ⟨_,mem_image.mpr ⟨x,mem_univ _,rfl⟩,
        _,mem_image.mpr ⟨s-x,mem_univ _,rfl⟩,?_⟩
      change (x+(s-x),f i*x+f j*(s-x)) = (s,y)
      exact Prod.ext (by dsimp; ring) (by dsimp; linear_combination eq)
    · refine ⟨_,mem_image.mpr ⟨x,mem_univ _,rfl⟩,
        _,mem_image.mpr ⟨x-s,mem_univ _,rfl⟩,?_⟩
      change (x-(x-s),f i*x-f j*(x-s)) = (s,y)
      exact Prod.ext (by dsimp; ring) (by dsimp; linear_combination eq)

def prime_coordinates (G : Type) [AddCommGroup G] (p r : ℕ) [Fact (Nat.Prime p)]
    (hc : Nat.card G = p) (hr : r ≠ 0) : GaloisField p r ≃+ V G r := by
  have cyclic := zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card hc)
  rw [hc] at cyclic
  have rank : Module.finrank (ZMod p) (GaloisField p r) =
      Module.finrank (ZMod p) (Fin r → ZMod p) := by
    rw [GaloisField.finrank p hr,Module.finrank_pi,Fintype.card_fin]
  let e := Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq rank)
  exact e.toAddEquiv.trans (AddEquiv.arrowCongr (Equiv.refl (Fin r)) cyclic)

lemma matched (d : Bool) {p r : ℕ} [hp : Fact (Nat.Prime p)]
    (hg : Nat.card G = p) (hh : Nat.card H = p)
    (hr : 1 ≤ r) (ht : t ≤ 2^r) : Family d t (V G r × V H r) := by
  let K := GaloisField p r
  have lim : t ≤ Nat.card K := by
    rw [GaloisField.card _ _ (by omega)]
    exact ht.trans (Nat.pow_le_pow_left hp.out.two_le _)
  exact (lines d K lim).move ((prime_coordinates G p r hg (by omega)).prodCongr
    (prime_coordinates H p r hh (by omega)))

lemma prime_subgroup (G : Type) [AddCommGroup G] [Finite G]
    {p a : ℕ} [Fact (Nat.Prime p)] (hd : p^a ∣ Nat.card G) :
    ∃ N : AddSubgroup G, Nat.card N = p^a := by
  obtain ⟨N,hN⟩ := Sylow.exists_subgroup_card_pow_prime (G:=Multiplicative G) p hd
  exact ⟨Subgroup.toAddSubgroup N,hN⟩

lemma prime_square (G : Type) [AddCommGroup G] [Finite G] (d : Bool)
    {p r : ℕ} [hp : Fact (Nat.Prime p)] (hg : Nat.card G = p^2)
    (hr : 1 ≤ r) (ht : t ≤ 2^r) :
    Family d t (V G r × V G r × V G r) := by
  obtain ⟨N,hn⟩ := prime_subgroup G (p:=p) (a:=1) (by rw [hg,pow_one,sq]; exact dvd_mul_right _ _)
  rw [pow_one] at hn
  have hq : Nat.card (G ⧸ N) = p := by
    apply Nat.eq_of_mul_eq_mul_right hp.out.pos
    rw [← hn,← N.card_eq_card_quotient_mul_card_addSubgroup,hg,hn,sq]
  exact ((subgroup_extension d N).power r).triple (matched d hq hq hr ht)
    (matched d hn hq hr ht) (matched d hn hn hr ht)

end PowerBases
end


open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases
variable {d : Bool} {t g n : ℕ} {G Q H : Type}
  [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]

lemma unit_family (d : Bool) (t : ℕ) (hc : Nat.card G = 1) : Family d t G := by
  have sub := (Nat.card_eq_one_iff_unique.mp hc).1
  exact ⟨fun _ => {0},fun _ => by simp,
    fun _ _ _ _ => ⟨0,mem_singleton_self _,0,mem_singleton_self _,sub.elim _ _⟩⟩

/-- Strip off prime or prime-square subgroups. Two equal blocks suffice
for an arbitrary order, and three suffice for a square order. -/
theorem layers (d : Bool) {a r : ℕ} (ha : a = 1 ∨ a = 2)
    (hr : 1 ≤ r) (ht : t ≤ 2^r) (u : ℕ) (G : Type) [AddCommGroup G]
    [Finite G] (hc : Nat.card G = u^a) : Family d t (V G ((a+1)*r)) := by
  induction u using Nat.strong_induction_on generalizing G with
  | h u ih =>
    by_cases hone : u = 1
    · exact unit_family d t (by rw [card_v,hc,hone,one_pow,one_pow])
    have hu : 0 < u := by
      by_contra! no
      have pos : 0 < Nat.card G := Nat.card_pos
      rw [hc,show u=0 by omega,zero_pow (by omega)] at pos
      omega
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd hone
    let : Fact (Nat.Prime p) := ⟨hp⟩
    have kpos : 0 < k := by by_contra! e; rw [show k=0 by omega,mul_zero] at hk; omega
    have klt : k < u := by
      have h := Nat.mul_le_mul_right k hp.two_le
      omega
    have cp : Nat.card G = p^a*k^a := by rw [hc,hk,mul_pow]
    obtain ⟨N,hn⟩ := prime_subgroup G (p:=p) (a:=a) (by rw [cp]; exact dvd_mul_right _ _)
    have cq : Nat.card (G ⧸ N) = k^a := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos a)
      rw [← hn,← N.card_eq_card_quotient_mul_card_addSubgroup,cp,hn,mul_comm]
    refine ((subgroup_extension d N).power _).combine (ih k klt (G ⧸ N) cq) ?_
    rcases ha with rfl|rfl
    · rw [pow_one] at hn
      rw [show (1+1)*r=r+r by omega]
      exact (matched d hn hn hr ht).move (split N r r).symm
    · rw [show (2+1)*r=r+(r+r) by omega]
      have s := prime_square N d hn hr ht
      exact (s.move ((AddEquiv.refl _).prodCongr (split N r r).symm)).move
        (split N r (r+r)).symm

lemma even_layers (d : Bool) (G : Type) [AddCommGroup G] [Finite G]
    (r : ℕ) (hr : t+1 ≤ r) : Family d t (V G (2*r)) :=
  layers d (a:=1) (Or.inl rfl) (by omega) (by have := Nat.lt_two_pow_self (n:=r); omega)
    (Nat.card G) G (by rw [pow_one])

/-- Every sufficiently large power of a group of square order has a
complementary family of any prescribed fixed size. -/
theorem square_layers (d : Bool) (G : Type) [AddCommGroup G] [Finite G]
    (hs : ∃ u : ℕ, Nat.card G = u^2) (s : ℕ) (h : 5*(t+1) ≤ s) :
    Family d t (V G s) := by
  obtain ⟨u,hu⟩ := hs
  by_cases hpar : s%2=0
  · have eq : 2*(s/2)=s := by omega
    exact eq ▸ even_layers d G (t:=t) (s/2) (by omega)
  let r := 2*(t/2)+1
  have r1 : 1 ≤ r := by unfold r; omega
  have rt : t ≤ r := by unfold r; omega
  have h1 : Family d t (V G (3*r)) :=
    layers d (a:=2) (Or.inr rfl) r1 (rt.trans (Nat.lt_two_pow_self.le)) u G hu
  let a := (s-3*r)/2
  have ha : t+1 ≤ a := by unfold a r; omega
  have e : 3*r+2*a=s := by unfold a r; omega
  exact e ▸ h1.join (even_layers d G a ha)

end PowerBases
end

/-! # IV. Correcting diagonal representations -/

open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases
variable {d : Bool} {t g n : ℕ} {G Q H : Type}
  [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]

/-- An explicit list of distinct ordered representations. -/
def Hits (d : Bool) (g : ℕ) (S T : Finset G) (x : G) : Prop :=
  ∃ f : Fin g ↪ (G × G), ∀ i, (f i).1 ∈ S ∧ (f i).2 ∈ T ∧ pair d (f i).1 (f i).2 = x

lemma basis_iff (A : Finset G) : Basis d g A ↔ ∀ x, Hits d g A A x := by
  classical
  unfold Basis reps
  refine forall_congr' fun x => ?_
  let F := (A ×ˢ A).filter fun p => pair d p.1 p.2 = x
  change g ≤ F.card ↔ _
  constructor
  · intro le
    obtain ⟨e⟩ : Nonempty (Fin g ↪ F) :=
      Function.Embedding.nonempty_of_card_le (by simpa using le)
    refine ⟨⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h)⟩,?_⟩
    intro i
    have h := mem_filter.mp (e i).property
    have h' := mem_product.mp h.1
    exact ⟨h'.1,h'.2,h.2⟩
  · rintro ⟨f,h⟩
    have sub : univ.image f ⊆ F := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(h i).1,(h i).2.1⟩,(h i).2.2⟩
    simpa [card_image_of_injective _ f.injective] using card_le_card sub

lemma Hits.move {S T : Finset G} {x : G} (h : Hits d g S T x)
    (e : G ≃+ H) [DecidableEq H] : Hits d g (S.image e) (T.image e) (e x) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.trans (e.prodCongr e).toEquiv.toEmbedding,?_⟩
  intro i
  obtain ⟨hl,hr,hx⟩ := hf i
  exact ⟨mem_image.mpr ⟨_,hl,rfl⟩,mem_image.mpr ⟨_,hr,rfl⟩,
    (map_pair e d (f i).1 (f i).2).trans (congrArg _ hx)⟩

lemma Basis.move {A : Finset G} (h : Basis d g A) (e : G ≃+ H) [DecidableEq H] :
    Basis d g (A.image e) := by
  rw [basis_iff] at *
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact (h y).move e

lemma complement (d : Bool) (G Q : Type) [AddCommGroup G] [AddCommGroup Q]
    [Finite G] [Finite Q] (hg : g ≤ Nat.card G) :
    ∃ S T : Finset (G × Q), S.card ≤ Nat.card G ∧ T.card ≤ g * Nat.card Q ∧
      ∀ x, Hits d g S T x := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype Q := Fintype.ofFinite Q
  obtain ⟨u⟩ : Nonempty (Fin g ↪ G) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hg)
  refine ⟨univ ×ˢ {0},(univ.image u) ×ˢ univ,?_,?_,?_⟩
  · simp [Nat.card_eq_fintype_card]
  · simp [Nat.card_eq_fintype_card,card_image_of_injective _ u.injective]
  rintro ⟨a,b⟩
  let f (i : Fin g) : (G × Q) × (G × Q) :=
    ((if d then a+u i else a-u i,0),(u i,if d then -b else b))
  have inj : Function.Injective f := by
    intro i j h
    exact u.injective (congrArg (fun p => p.2.1) h)
  refine ⟨⟨f,inj⟩,fun i => ⟨mem_product.mpr ⟨mem_univ _,mem_singleton_self _⟩,
    mem_product.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,mem_univ _⟩,?_⟩⟩
  change pair d (f i).1 (f i).2 = (a,b)
  rw [pair_prod]
  cases d <;> simp [f,pair]

lemma minimum_le {A : Finset G} (h : Basis d g A) : minimum d g G ≤ A.card :=
  Nat.sInf_le ⟨A,h,rfl⟩

lemma optimal (d : Bool) (G : Type) [AddCommGroup G] [Finite G] (hg : g ≤ Nat.card G) :
    ∃ A : Finset G, Basis d g A ∧ A.card = minimum d g G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hu : Basis d g (univ : Finset G) := by
    obtain ⟨e⟩ : Nonempty (Fin g ↪ G) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hg)
    rw [basis_iff]
    intro x
    let f (i : Fin g) := (e i,if d then e i - x else x - e i)
    have hi : Function.Injective f := fun _ _ h => e.injective (congrArg Prod.fst h)
    refine ⟨⟨f,hi⟩,fun i => ⟨mem_univ _,mem_univ _,?_⟩⟩
    change pair d (f i).1 (f i).2 = x
    cases d <;> simp [pair,f]
  have s : {k : ℕ | ∃ A : Finset G, Basis d g A ∧ A.card=k}.Nonempty :=
    ⟨_,univ,hu,rfl⟩
  exact Nat.sInf_mem s

end PowerBases
end


open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases
variable {d : Bool} {t g n : ℕ} {G Q H : Type}
  [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]

/-- Enlarge a basis in a direct product. Exceptional targets of the form
a+a (or a-a) share one common second fibre at zero. -/
theorem lift_basis {A : Finset G} (ha : Basis d g A)
    (fam : Family d A.card H) (S T : Finset H) (h : ∀ y, Hits d g S T y) :
    ∃ B : Finset (G × H), Basis d g B ∧
      B.card ≤ A.card*Nat.sqrt (Nat.card H)+A.card*S.card+T.card := by
  classical
  let k := Nat.sqrt (Nat.card H)
  obtain ⟨P,sz,hP⟩ := fam
  let ix : A ≃ Fin A.card := Fintype.equivFinOfCardEq (by simp)
  let row (a : G) := if z : a ∈ A then P (ix ⟨a,z⟩) else ∅
  let E := A.image fun a => pair d a a
  let M := A.biUnion (fun a => ({a} : Finset G) ×ˢ row a)
  let B := M ∪ (E ×ˢ S) ∪ (({0} : Finset G) ×ˢ T)
  have main (a : G) (ha : a ∈ A) (x : H) (hx : x ∈ P (ix ⟨a,ha⟩)) : (a,x) ∈ B := by
    have hrow : x ∈ row a := by simpa only [row,dif_pos ha] using hx
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
      ⟨a,ha,mem_product.mpr ⟨mem_singleton_self _,hrow⟩⟩))
  have cost : M.card ≤ A.card*k := by
    refine card_biUnion_le.trans ?_
    have cle (a : G) (ha : a ∈ A) : (({a} : Finset G) ×ˢ row a).card ≤ k := by
      have le' : (P (ix ⟨a,ha⟩)).card ≤ k := Nat.le_sqrt.mpr
        (by rw [← sq]; exact sz _)
      simpa [row,ha] using le'
    exact (sum_le_sum cle).trans_eq (by simp)
  refine ⟨B,(basis_iff B).mpr ?_,?_⟩
  · rintro ⟨x,y⟩
    by_cases diag : x ∈ E
    · obtain ⟨f,hf⟩ := h y
      let F (i : Fin g) := ((x,(f i).1),((0:G),(f i).2))
      have inj : Function.Injective F := by
        intro i j eq
        exact f.injective (congrArg (fun p => (p.1.2,p.2.2)) eq)
      refine ⟨⟨F,inj⟩,fun i => ?_⟩
      obtain ⟨fi,gi,eq⟩ := hf i
      refine ⟨mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨diag,fi⟩)),
        mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,gi⟩),?_⟩
      change pair d (F i).1 (F i).2 = (x,y)
      rw [pair_prod]
      exact Prod.ext (by change pair d x 0 = x; cases d <;> simp [pair]) eq
    obtain ⟨f,hf⟩ := (basis_iff A).mp ha x
    have one (i : Fin g) : ∃ a b : H, ((f i).1,a) ∈ B ∧ ((f i).2,b) ∈ B ∧ pair d a b = y := by
      obtain ⟨fi,gi,e⟩ := hf i
      have ne : ix ⟨(f i).1,fi⟩ ≠ ix ⟨(f i).2,gi⟩ := by
        intro he
        have same : (f i).1 = (f i).2 := congrArg Subtype.val (ix.injective he)
        rw [← same] at e
        exact diag (mem_image.mpr ⟨_,fi,e⟩)
      obtain ⟨a,aa,b,bb,ab⟩ := hP _ _ ne y
      exact ⟨a,b,main _ fi _ aa,main _ gi _ bb,ab⟩
    choose a b ok using one
    let F (i : Fin g) := (((f i).1,a i),((f i).2,b i))
    have inj : Function.Injective F := by
      intro i j eq
      exact f.injective (congrArg (fun p => (p.1.1,p.2.1)) eq)
    refine ⟨⟨F,inj⟩,fun i => ⟨(ok i).1,(ok i).2.1,?_⟩⟩
    change pair d (F i).1 (F i).2 = (x,y)
    rw [pair_prod]
    exact Prod.ext (hf i).2.2 (ok i).2.2
  · refine (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add cost ?_)) ?_)
    · rw [card_product]
      exact Nat.mul_le_mul_right _ card_image_le
    · simp

end PowerBases
end

/-! # V. The normalized transfer inequality -/

open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases
variable {d : Bool} {t g n : ℕ} {G Q H : Type}
  [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]

lemma supplements (d : Bool) (G : Type) [AddCommGroup G] [Finite G]
    {a b s : ℕ} (eq : s = a+b) (hg : g ≤ Nat.card G ^ a) :
    ∃ S T : Finset (V G s), S.card ≤ Nat.card G ^ a ∧ T.card ≤ g*Nat.card G ^ b ∧
      ∀ x, Hits d g S T x := by
  classical
  subst s
  let e := (split G a b).symm
  obtain ⟨S,T,hS,hT,h⟩ := complement d (V G a) (V G b) (g:=g) (by rw [card_v]; exact hg)
  rw [card_v] at hS hT
  refine ⟨S.image e,T.image e,card_image_le.trans hS,card_image_le.trans hT,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact (h y).move e

theorem bound (d : Bool) (G : Type) [AddCommGroup G] [Finite G] {a b s : ℕ}
    (eq : s=a+b) (hn : g ≤ Nat.card G ^ n) (hg : g ≤ Nat.card G ^ a)
    (hf : Family d (minimum d g (V G n)) (V G s)) :
    minimum d g (V G (n+s)) ≤
      minimum d g (V G n)*Nat.sqrt (Nat.card G ^ s)+
      minimum d g (V G n)*Nat.card G ^ a+g*Nat.card G ^ b := by
  classical
  obtain ⟨A,hA,ca⟩ := optimal d (V G n) (g:=g) (by rw [card_v]; exact hn)
  rw [← ca] at hf ⊢
  obtain ⟨S,T,hs,ht,h⟩ := supplements d G eq hg
  obtain ⟨B,hB,c⟩ := lift_basis hA hf S T h
  rw [card_v] at c
  have up := minimum_le (hB.move (split G n s).symm)
  exact up.trans (card_image_le.trans (c.trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left A.card hs) _) ht)))

lemma growth {x m : ℕ} (hm : 2 ≤ m) : x ≤ m^x :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm x)

/-- Taking a shorter first factor makes the repeated supplement cheap.
The second supplement is shared by all exceptional sums. -/
lemma scales {a b m s L : ℕ} (hm : 2 ≤ m)
    (h1 : 2*(a+L) ≤ s) (h2 : 2*b ≤ s+2*(L+1)) :
    Nat.sqrt (m^s)^2 ≤ m^s ∧ (m^a*L)^2 ≤ m^s ∧ (m^b)^2 ≤ m^s*(m^(L+1))^2 := by
  refine ⟨by rw [sq]; exact Nat.sqrt_le _,?_,?_⟩
  · calc
      _ ≤ (m^a*m^L)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (growth hm)) _
      _ = m^(2*(a+L)) := by rw [← pow_add,← pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) h1
  · rw [← pow_mul,← pow_mul,← pow_add,mul_comm b 2,mul_comm (L+1) 2]
    exact Nat.pow_le_pow_right (by omega) h2

end PowerBases
end


open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases
variable {d : Bool} {t g n : ℕ} {G Q H : Type}
  [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]

lemma normalize {A B L P U W R X Y g : ℝ}
    (x : 0 < X) (y : 0 < Y) (a : 0 ≤ A) (l : 0 ≤ L) (g0 : 0 ≤ g)
    (hb : B ≤ A*P+A*U+g*W)
    (p : P ≤ Y) (u : U*L ≤ Y) (w : W ≤ Y*R) (r : g*R*L ≤ X) :
    L*(B/(X*Y)) ≤ (L+1)*(A/X)+1 := by
  have h1 := mul_le_mul_of_nonneg_left p (mul_nonneg a l)
  have h2 := mul_le_mul_of_nonneg_left u a
  have h3 := mul_le_mul_of_nonneg_left w (mul_nonneg g0 l)
  have h4 := mul_le_mul_of_nonneg_right r y.le
  have h5 := mul_le_mul_of_nonneg_left hb l
  field_simp
  linarith

/-- Pass from a fixed prefix to a longer power. The two thresholds are
allowed to depend on the error parameter L, then on the prefix. -/
theorem transfer (d : Bool) (G : Type) [AddCommGroup G] [Finite G]
    (m2 : 2 ≤ Nat.card G) {L n s : ℕ} (hg : 0 < g)
    (base : g ≤ n) (large : (g*Nat.card G^(L+1)*L)^2 ≤ n)
    (tail : 2*(g+L) ≤ s)
    (hf : Family d (minimum d g (V G n)) (V G s)) :
    (L:ℝ)*score d g G (n+s) ≤ (L+1:ℝ)*score d g G n + 1 := by
  let m := Nat.card G
  let a := s/2-L
  let b := s-a
  have sum : s=a+b := by unfold b a; omega
  have ga : g ≤ a := by unfold a; omega
  have h1 : 2*(a+L) ≤ s := by unfold a; omega
  have h2 : 2*b ≤ s+2*(L+1) := by unfold b a; omega
  have bd := bound d G sum (base.trans (growth m2)) (ga.trans (growth m2)) hf
  obtain ⟨f1,f2,f3⟩ := scales m2 h1 h2
  have f4 : (g*m^(L+1)*L)^2 ≤ g*m^n :=
    (large.trans (growth m2)).trans (Nat.le_mul_of_pos_left _ hg)
  have mpos : 0 < (Nat.card G:ℝ) := by exact_mod_cast (show 0 < Nat.card G by omega)
  unfold score
  rw [pow_add,← mul_assoc,Real.sqrt_mul (by positivity)]
  refine normalize (P:=(Nat.sqrt (m^s):ℝ)) (U:=((m:ℝ)^a))
    (W:=((m:ℝ)^b)) (R:=(m:ℝ)^(L+1)) (g:=(g:ℝ))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_
  · unfold m
    exact_mod_cast bd
  · apply Real.le_sqrt_of_sq_le
    unfold m
    exact_mod_cast f1
  · apply Real.le_sqrt_of_sq_le
    unfold m
    exact_mod_cast f2
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    unfold m
    exact_mod_cast f3
  · apply Real.le_sqrt_of_sq_le
    unfold m at *
    exact_mod_cast f4

end PowerBases
end

/-! # VI. Convergence of the two minimum sizes -/

open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases
variable {d : Bool} {t g n : ℕ} {G Q H : Type}
  [AddCommGroup G] [AddCommGroup Q] [AddCommGroup H]

/-- A single low value arbitrarily far out controls a whole tail. -/
lemma convergence {F : ℕ → ℝ} (h0 : ∀ i, 0 ≤ F i)
    (h : ∀ L : ℕ, ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      (L:ℝ)*F j ≤ (L+1:ℝ)*F i+1) :
    ∃ c : ℝ, Tendsto F atTop (𝓝 c) := by
  obtain ⟨i,hi⟩ := (h 1).exists
  have hu : IsBoundedUnder (· ≤ ·) atTop F := by
    refine ⟨2*F i+1,?_⟩
    change ∀ᶠ j in atTop, F j ≤ 2*F i+1
    filter_upwards [hi] with j hj
    norm_num at hj
    exact hj
  have hl : IsBoundedUnder (· ≥ ·) atTop F :=
    ⟨0,show ∀ᶠ i in atTop, F i ≥ 0 from Eventually.of_forall h0⟩
  refine tendsto_of_no_upcrossings dense_univ ?_ hu hl
  rintro a _ b _ ab ⟨fa,fb⟩
  obtain ⟨L,hL⟩ := exists_nat_gt ((a+1)/(b-a))
  have gap := (div_lt_iff₀ (sub_pos.mpr ab)).mp hL
  obtain ⟨i,ia,hj⟩ := (fa.and_eventually (h L)).exists
  obtain ⟨j,jb,u⟩ := (fb.and_eventually hj).exists
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sub_nonneg.mpr ia.le),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sub_nonneg.mpr jb.le)]

theorem along (d : Bool) (g : ℕ) (G : Type) [AddCommGroup G] [Finite G]
    (hg : 0 < g) (hm : 2 ≤ Nat.card G)
    (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n)
    (step : ∀ t i, ∀ᶠ j in atTop, ∃ s, f j = f i+s ∧ Family d t (V G s)) :
    ∃ c : ℝ, Tendsto (fun n => score d g G (f n)) atTop (𝓝 c) := by
  apply convergence (fun i => by unfold score; positivity)
  intro L
  filter_upwards [eventually_ge_atTop g,eventually_ge_atTop ((g*Nat.card G^(L+1)*L)^2)]
    with i hi hL
  filter_upwards [step (minimum d g (V G (f i))) i,
    eventually_ge_atTop (f i+2*(g+L))] with j hstep hj
  obtain ⟨s,es,hs⟩ := hstep
  rw [es]
  exact transfer d G hm hg (hi.trans (hf i)) (hL.trans (hf i))
    (by have := hf j; omega) hs

/-- Even and odd exponents, with no restriction on the primary decomposition. -/
theorem parity (d : Bool) (g : ℕ) (G : Type) [AddCommGroup G] [Finite G]
    (hg : 0 < g) (hm : 2 ≤ Nat.card G) (b : ℕ) :
    ∃ c : ℝ, Tendsto (fun n => score d g G (2*n+b)) atTop (𝓝 c) := by
  refine along d g G hg hm (fun n => 2*n+b) (fun n => by omega) ?_
  intro t i
  filter_upwards [eventually_ge_atTop (i+t+1)] with j hj
  exact ⟨2*(j-i),by omega,even_layers d G _ (by omega)⟩

/-- Convergence through all exponents for every square order. -/
theorem square_order (d : Bool) (g : ℕ) (G : Type) [AddCommGroup G] [Finite G]
    (hg : 0 < g) (hm : 2 ≤ Nat.card G) (hs : ∃ u : ℕ, Nat.card G = u^2) :
    ∃ c : ℝ, Tendsto (score d g G) atTop (𝓝 c) := by
  refine along d g G hg hm id (fun _ => le_rfl) ?_
  intro t i
  filter_upwards [eventually_ge_atTop (i+5*(t+1))] with j hj
  exact ⟨j-i,by simp only [id]; omega,square_layers d G hs _ (by omega)⟩

end PowerBases
end

open Finset Filter
open scoped Topology
noncomputable section
namespace PowerBases

/-- The $g$-additive and $g$-difference minima use ordered representations. -/
def nu (g : ℕ) (G : Type) [AddCommGroup G] := minimum false g G

def eta (g : ℕ) (G : Type) [AddCommGroup G] := minimum true g G

theorem additive_count {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) :
    reps false A x = ((A ×ˢ A).filter (fun p => p.1+p.2=x)).card := by
  simp [reps,pair]

theorem difference_count {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) :
    reps true A x = ((A ×ˢ A).filter (fun p => p.1-p.2=x)).card := by
  simp [reps,pair]

/-- Li and Yip, Section 5, Question 2, for every nontrivial square order. -/
theorem additive_limit (g : ℕ) (G : Type) [AddCommGroup G] [Finite G]
    (hg : 0 < g) (hm : 2 ≤ Nat.card G) (hs : ∃ u : ℕ, Nat.card G = u^2) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (nu g (V G n) : ℝ) /
      Real.sqrt ((g:ℝ)*(Nat.card G:ℝ)^n)) atTop (𝓝 c) :=
  square_order false g G hg hm hs

theorem difference_limit (g : ℕ) (G : Type) [AddCommGroup G] [Finite G]
    (hg : 0 < g) (hm : 2 ≤ Nat.card G) (hs : ∃ u : ℕ, Nat.card G = u^2) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (eta g (V G n) : ℝ) /
      Real.sqrt ((g:ℝ)*(Nat.card G:ℝ)^n)) atTop (𝓝 c) :=
  square_order true g G hg hm hs

/-- Every finite nontrivial abelian group, either parity, either operation. -/
theorem parity_limits (g : ℕ) (G : Type) [AddCommGroup G] [Finite G]
    (hg : 0 < g) (hm : 2 ≤ Nat.card G) (b : ℕ) :
    (∃ c : ℝ, Tendsto (fun n : ℕ => (nu g (V G (2*n+b)) : ℝ) /
      Real.sqrt ((g:ℝ)*(Nat.card G:ℝ)^(2*n+b))) atTop (𝓝 c)) ∧
    (∃ c : ℝ, Tendsto (fun n : ℕ => (eta g (V G (2*n+b)) : ℝ) /
      Real.sqrt ((g:ℝ)*(Nat.card G:ℝ)^(2*n+b))) atTop (𝓝 c)) :=
  ⟨parity false g G hg hm b,parity true g G hg hm b⟩

end PowerBases
end

open Finset Filter
open scoped Topology
theorem solution :
    ∀ (g : ℕ) (G : Type) [AddCommGroup G] [Finite G], 0 < g → 2 ≤ Nat.card G →
    let r (d : Bool) {X : Type} [AddCommGroup X] (A : Finset X) (x : X) : ℕ := by
      classical
      exact ((A ×ˢ A).filter fun p => (if d then p.1-p.2 else p.1+p.2) = x).card
    let m (d : Bool) (n : ℕ) := sInf {k : ℕ | ∃ A : Finset (Fin n → G),
      (∀ x, g ≤ r d A x) ∧ A.card = k}
    let F (d : Bool) (n : ℕ) := (m d n : ℝ) / Real.sqrt ((g:ℝ)*(Nat.card G:ℝ)^n)
    ∀ d : Bool, ((∃ u : ℕ, Nat.card G = u^2) → ∃ c : ℝ, Tendsto (F d) atTop (𝓝 c)) ∧
      (∀ b : ℕ, ∃ c : ℝ, Tendsto (fun n => F d (2*n+b)) atTop (𝓝 c)) := by
  intro g G inst fin hg hm
  dsimp only
  intro d
  exact ⟨PowerBases.square_order d g G hg hm,PowerBases.parity d g G hg hm⟩
