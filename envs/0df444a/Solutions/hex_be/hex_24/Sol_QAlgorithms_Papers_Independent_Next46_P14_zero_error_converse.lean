-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P14.zero_error_converse
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:33:30.143506+00:00
-- url     : https://prove2.me/submissions/bbede424-7e16-4992-96c5-33c08cfd4365

import Definitions.hex_bd.hex_63.Def_QAlgorithms_Papers_Independent_Next46_P14
import Mathlib
/-
QAlgorithms.Papers.Independent.Next46.P14.zero_error_converse
be2408c2-9cc2-4ffc-96db-95893c8a03f9

Fix a supported user seed for request k. Set all other messages to zero and
vary message k over M = p^(ℓ_k L) values. Every server's marginal answer law
is independent of the chosen value. Indeed user privacy makes its query
possible for another request j. Under that request, zero error recovers
message j from the user view. Database privacy makes that view independent of
the other messages jointly. Thus fixing the user seed and message j leaves
the answer distribution unchanged as message k varies.

Choose any one server and any answer in its marginal support. All M values
can produce that answer. Zero error forces the remaining answer tuples to be
distinct. Counting them and summing over the omitted server gives
N ℓ_k L ≤ (N−1)D.

Write P for the shared seed law, P_x for the joint answer law on message x,
and Q for the product of the common marginals. Deterministic postprocessing
gives ∑ P(s)^N ≤ ∑ P_x(a)^N. Each P_x(a)^N ≤ Q(a), and all positive atoms
of P_x decode to x. These decoding regions are disjoint, so
M ∑ P(s)^N ≤ 1. This stronger power-sum bound implies the entropy bound by
applying log t ≤ t−1 to t = M P(s)^(N−1) and weighting by P(s).
The summation uses nonnegative extended reals and permits infinite entropy.
-/

noncomputable section
open scoped ENNReal NNReal Topology
open QAlgorithms.Papers.Independent.Next46.P14
namespace Converse
variable {m : SpirParameters} {L : ℕ}

abbrev DB (m : SpirParameters) (L : ℕ) := Messages m L
abbrev Output (m : SpirParameters) := Fin m.N → List (ZMod m.p)
def answers (b : SpirProtocol m L) (j : Fin m.K) (h : ℕ) (w : DB m L) (s : ℕ) : Output m :=
  fun n => observedAnswer b j n (w,h,s)

lemma supp (b : SpirProtocol m L) (w : DB m L) {h s : ℕ} (hh : h ∈ b.userSeed.support)
    (hs : s ∈ b.sharedSeed.support) : (w,h,s) ∈ (dataLaw b).support := by
  unfold dataLaw
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨w, ?_, (PMF.mem_support_bind_iff _ _ _).mpr
    ⟨h, hh, (PMF.mem_support_map_iff _ _ _).mpr ⟨s,hs,rfl⟩⟩⟩
  simp

lemma dec (b : SpirProtocol m L) (hc : ZeroError b) (j : Fin m.K) (w : DB m L)
    {h s : ℕ} (hh : h ∈ b.userSeed.support) (hs : s ∈ b.sharedSeed.support) :
    b.decode j h (b.query j h) (answers b j h w s) = w j := by
  by_contra he
  have h0 := hc j
  unfold errorProbability at h0
  have h1 := (ENNReal.toReal_eq_zero_iff _).mp h0
  have h2 := PMF.apply_eq_zero_iff _ _ |>.mp (h1.resolve_right (PMF.apply_ne_top _ _))
  apply h2
  apply (PMF.mem_support_map_iff _ _ _).mpr
  exact ⟨(w,h,s), supp b w hh hs, decide_eq_true he⟩

def rest (j : Fin m.K) (w : DB m L) := fun i : {i : Fin m.K // i ≠ j} => w i.val

lemma rest_eq (b : SpirProtocol m L) (j : Fin m.K) (w v : DB m L) :
    (dataLaw b).map (undesired j) (rest j w) = (dataLaw b).map (undesired j) (rest j v) := by
  let e : Equiv.Perm (DB m L) := Equiv.addRight (w-v)
  simp only [dataLaw, PMF.map_bind, PMF.bind_apply, PMF.map_comp, PMF.map_apply,
    Function.comp_apply, PMF.uniformOfFintype_apply]
  rw [← e.tsum_eq]
  -- Translation by w-v carries the fiber over v to the fiber over w.
  congr 1
  funext x
  have r : rest j w = rest j (e x) ↔ rest j v = rest j x := by
    simp only [rest, e, Equiv.coe_addRight, Pi.add_apply, Pi.sub_apply, funext_iff]
    apply forall_congr'; intro i; apply forall_congr'; intro l
    constructor
    · intro eq; linear_combination (norm := abel) eq
    · intro eq; linear_combination (norm := abel) eq
  simp only [show ∀ y : DB m L, ∀ h s : ℕ, undesired j (y,h,s) = rest j y from
    fun _ _ _ => rfl, r]

lemma atom (b : SpirProtocol m L) (hc : ZeroError b) (j : Fin m.K)
    (w : DB m L) {h : ℕ} (hh : h ∈ b.userSeed.support) (a : Output m)
    (hd : b.decode j h (b.query j h) a = w j) :
    ((dataLaw b).map (fun x => (undesired j x, userView b j x)))
      (rest j w, b.query j h, a, h) =
    (PMF.uniformOfFintype (DB m L)) w * (b.userSeed h *
      (b.sharedSeed.map (answers b j h w)) a) := by
  classical
  simp only [dataLaw, PMF.map_bind, PMF.bind_apply, PMF.map_comp, PMF.map_apply,
    Function.comp_apply]
  rw [tsum_eq_single w]
  · congr 1
    rw [tsum_eq_single h]
    · congr 1
      apply tsum_congr
      intro s
      simp only [userView, Prod.mk.injEq, true_and, and_true]
      rw [show undesired j (w,h,s) = rest j w by rfl]
      simp only [true_and]
      unfold answers
      split <;> rfl
    · intro t ht
      simp [userView, Ne.symm ht]
  · intro v hv
    apply mul_eq_zero_of_right
    apply ENNReal.tsum_eq_zero.mpr
    intro t
    apply mul_eq_zero_of_right
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    split
    · rename_i eq
      by_cases hs : b.sharedSeed s = 0
      · exact hs
      exfalso
      change (rest j w, b.query j h, a, h) = (rest j v, b.query j t, answers b j t v s, t) at eq
      simp only [Prod.mk.injEq] at eq
      rcases eq with ⟨he, _, ha, rfl⟩
      apply hv
      funext i
      by_cases hij : i = j
      · subst i
        exact (dec b hc j v hh hs).symm.trans (ha ▸ hd)
      · exact (congrFun he ⟨i,hij⟩).symm
    · rfl

lemma joint_same (b : SpirProtocol m L) (hc : ZeroError b) (hp : Private b)
    (j : Fin m.K) {h : ℕ} (hh : h ∈ b.userSeed.support)
    (w v : DB m L) (he : w j = v j) :
    b.sharedSeed.map (answers b j h w) = b.sharedSeed.map (answers b j h v) := by
  ext a
  by_cases hd : b.decode j h (b.query j h) a = w j
  · have eq := atom b hc j w hh a hd
    have eq' := atom b hc j v hh a (hd.trans he)
    rw [hp.2 j, rest_eq b j w v] at eq
    rw [hp.2 j] at eq'
    have hu : (PMF.uniformOfFintype (DB m L)) v =
        (PMF.uniformOfFintype (DB m L)) w := by simp
    rw [hu] at eq'
    have h0 : (PMF.uniformOfFintype (DB m L)) w ≠ 0 := by
      rw [← PMF.mem_support_iff]; simp
    exact (ENNReal.mul_right_inj hh (b.userSeed.apply_ne_top h)).mp
      ((ENNReal.mul_right_inj h0 (PMF.apply_ne_top _ w)).mp (eq.symm.trans eq'))
  · have hz (x : DB m L) (hx : w j = x j) : (b.sharedSeed.map (answers b j h x)) a = 0 := by
      rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
      rintro ⟨s,hs,rfl⟩
      exact hd ((dec b hc j x hh hs).trans hx.symm)
    rw [hz w rfl, hz v he]

def db (k : Fin m.K) (x : Message m L k) : DB m L := Function.update 0 k x

lemma marginal (b : SpirProtocol m L) (hc : ZeroError b) (hp : Private b)
    (hK : 2 ≤ m.K) (k : Fin m.K) {h : ℕ} (hh : h ∈ b.userSeed.support)
    (n : Fin m.N) (x y : Message m L k) :
    b.sharedSeed.map (fun s => answers b k h (db k x) s n) =
    b.sharedSeed.map (fun s => answers b k h (db k y) s n) := by
  let _ : Nontrivial (Fin m.K) := Fin.nontrivial_iff_two_le.mpr hK
  obtain ⟨j,hj⟩ := exists_ne k
  obtain ⟨s,hs⟩ := b.sharedSeed.support_nonempty
  have hu : serverView b k n (0,h,s) ∈ ((dataLaw b).map (serverView b j n)).support := by
    rw [← hp.1 k j n]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, supp b 0 hh hs,rfl⟩
  obtain ⟨⟨w,t,u⟩,hw,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
  have hq : b.query j t n = b.query k h n := congrArg Prod.fst eq
  unfold dataLaw at hw
  obtain ⟨_,_,hw'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨t',ht,hu'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw'
  obtain ⟨_,_,ht'⟩ := (PMF.mem_support_map_iff _ _ _).mp hu'
  have ht0 : t' = t := congrArg (fun z => z.2.1) ht'
  subst t'
  have same := joint_same b hc hp j ht (db k x) (db k y) (by simp [db,hj])
  have hproj := congrArg (fun p : PMF (Output m) => p.map (fun a => a n)) same
  simpa only [PMF.map_comp, Function.comp_def, answers, observedAnswer, hq] using hproj

end Converse
end

noncomputable section
open scoped ENNReal
namespace Converse
variable {X : Type} [Fintype X] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)]

lemma mass_le {A B : Type} (p : PMF A) (f : A → B) (a : A) :
    p a ≤ (p.map f) (f a) := by
  classical
  rw [PMF.map_apply]
  exact le_trans (by simp : p a ≤ if f a = f a then p a else 0)
    (ENNReal.le_tsum (f := fun t => @ite ℝ≥0∞ (f a = f t) (Classical.propDecidable _) (p t) 0) a)

lemma power_map {B : Type} (p : PMF ℕ) (f : ℕ → B) (n : ℕ) :
    (∑' s, p s ^ (n+1)) ≤ ∑' y, ((p.map f) y) ^ (n+1) := by
  classical
  calc
    _ ≤ ∑' s, p s * ((p.map f) (f s)) ^ n := by
      apply ENNReal.tsum_le_tsum
      intro s
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le (mass_le p f s) n) bot_le
    _ = ∑' s, ∑' y, (if y = f s then p s else 0) * ((p.map f) y) ^ n := by
      apply tsum_congr
      intro s
      rw [tsum_eq_single (f s)]
      · simp
      · intro y hy; simp [hy]
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro y
      rw [ENNReal.tsum_mul_right, pow_succ']
      congr 1
      rw [PMF.map_apply]

theorem collision (p : PMF ℕ) (f : X → ℕ → ∀ i, Y i) (g : (∀ i, Y i) → X)
    (x₀ : X) (hn : 1 ≤ N) (hd : ∀ x s, s ∈ p.support → g (f x s) = x)
    (hm : ∀ x i, p.map (fun s => f x s i) = p.map (fun s => f x₀ s i)) :
    (Fintype.card X : ℝ≥0∞) * (∑' s, p s ^ N) ≤ 1 := by
  classical
  let Q := fun i => p.map (fun s => f x₀ s i)
  let q := fun a : ∀ i, Y i => ∏ i, Q i (a i)
  have hq : (∑' a, q a) = 1 := by
    rw [tsum_fintype]
    unfold q
    rw [← Fintype.prod_sum (fun i => fun y => Q i y)]
    have hp (i : Fin N) : (∑ y, Q i y) = 1 := by simpa only [tsum_fintype] using (Q i).tsum_coe
    simp only [hp, Finset.prod_const_one]
  have hx (x : X) (a : ∀ i, Y i) :
      (p.map (f x) a)^N ≤ if g a = x then q a else 0 := by
    split
    · have le (i : Fin N) : p.map (f x) a ≤ Q i (a i) := by
        have h := mass_le (p.map (f x)) (fun y => y i) a
        rw [PMF.map_comp] at h
        unfold Q
        rw [← hm x i]
        exact h
      simpa [q] using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin N => p.map (f x) a)
        (g := fun i => Q i (a i)) (fun _ _ => bot_le) (fun i _ => le i)
    · rename_i he
      have hz : p.map (f x) a = 0 := by
        rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨s,hs,rfl⟩
        exact he (hd x s hs)
      simp [hz, show N ≠ 0 by omega]
  calc
    _ = ∑' _ : X, ∑' s, p s ^ N := by simp [tsum_fintype]
    _ ≤ ∑' x : X, ∑' a, if g a = x then q a else 0 := by
      apply ENNReal.tsum_le_tsum
      intro x
      have h := power_map p (f x) (N-1)
      rw [Nat.sub_add_cancel hn] at h
      exact h.trans (ENNReal.tsum_le_tsum (hx x))
    _ = 1 := by
      rw [ENNReal.tsum_comm]
      simpa using hq

theorem erased_card (p : PMF ℕ) (f : X → ℕ → ∀ i, Y i) (g : (∀ i, Y i) → X)
    (x₀ : X) (hd : ∀ x s, s ∈ p.support → g (f x s) = x)
    (hm : ∀ x i, p.map (fun s => f x s i) = p.map (fun s => f x₀ s i)) (i : Fin N) :
    Fintype.card X ≤ ∏ j : {j : Fin N // j ≠ i}, Fintype.card (Y j) := by
  classical
  obtain ⟨s₀,hs₀⟩ := p.support_nonempty
  have hit (x : X) : ∃ s ∈ p.support, f x s i = f x₀ s₀ i := by
    rw [← PMF.mem_support_map_iff (fun s => f x s i) p, hm]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s₀,hs₀,rfl⟩
  choose s hs eq using hit
  let F := fun x : X => fun j : {j : Fin N // j ≠ i} => f x (s x) j.val
  have inj : Function.Injective F := by
    intro x y h
    have he : f x (s x) = f y (s y) := by
      funext j
      by_cases hj : j = i
      · subst j; exact (eq x).trans (eq y).symm
      · exact congrFun h ⟨j,hj⟩
    exact (hd x _ (hs x)).symm.trans ((congrArg g he).trans (hd y _ (hs y)))
  simpa only [Fintype.card_pi] using Fintype.card_le_of_injective F inj

end Converse
end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace Converse

theorem entropy_of_power {p N l : ℕ} (P : PMF ℕ) (hp : 1 < p) (hn : 2 ≤ N)
    (h : (p:ℝ≥0∞)^l * (∑' s, P s ^ N) ≤ 1) :
    ENNReal.ofReal ((l:ℝ) / ((N:ℝ)-1)) ≤ spirEntropy p P := by
  let d := ((N:ℝ)-1) * Real.log p
  let c := (l:ℝ)/((N:ℝ)-1)
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hb := Real.log_pos hp'
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hd : 0 < d := mul_pos (sub_pos.mpr hn') hb
  have hc : 0 ≤ c := div_nonneg (by positivity) (sub_pos.mpr hn').le
  have pp : (0:ℝ) < p := by linarith
  have row (x : ℝ) (hx : 0 ≤ x) :
      (c + 1/d)*x ≤ -x * Real.log x / Real.log p + 1/d * ((p:ℝ)^l*x^N) := by
    rcases hx.eq_or_lt with rfl | hx
    · simp [show N ≠ 0 by omega]
    have ha := Real.log_le_sub_one_of_pos (show 0 < (p:ℝ)^l * x^(N-1) by positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at ha
    have he : x ^ N = x ^ (N-1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    rw [he]
    unfold c d
    have hn0 := sub_pos.mpr hn'
    field_simp
    linarith only [ha]
  let T := fun s => ENNReal.ofReal (-(P s).toReal * Real.log ((P s).toReal) / Real.log (p:ℝ))
  let B := ENNReal.ofReal (1/d)
  have term (s : ℕ) :
      (ENNReal.ofReal c + B) * P s ≤ T s + B * ((p:ℝ≥0∞)^l * P s^N) := by
    have hr := ENNReal.ofReal_le_ofReal (row (P s).toReal ENNReal.toReal_nonneg)
    have hz : (P s).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one s)
    have he : 0 ≤ -(P s).toReal * Real.log ((P s).toReal) / Real.log (p:ℝ) :=
      div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg)
        (Real.log_nonpos ENNReal.toReal_nonneg hz)) hb.le
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hc (by positivity),
        ENNReal.ofReal_add he (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 1/d),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (p:ℝ)^l),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (P.apply_ne_top s)] at hr
    exact hr
  have total := ENNReal.tsum_le_tsum term
  rw [ENNReal.tsum_mul_left, P.tsum_coe, mul_one, ENNReal.tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left] at total
  have hB : B * ((p:ℝ≥0∞)^l * ∑' s, P s ^ N) ≤ B :=
    (mul_le_mul_of_nonneg_left h bot_le).trans_eq (mul_one _)
  exact ENNReal.le_of_add_le_add_right (show B ≠ ⊤ from ENNReal.ofReal_ne_top)
    (total.trans (add_le_add le_rfl hB))

end Converse
end

open scoped ENNReal NNReal Topology
open QAlgorithms.Papers.Independent.Next46.P14
namespace Converse

def pack {p : ℕ} (n : ℕ) (a : List (ZMod p)) : Fin n → ZMod p :=
  fun i => a[i.val]?.getD 0

lemma pack_ok {p n : ℕ} (a : List (ZMod p)) (ha : a.length = n) :
    List.ofFn (pack n a) = a := by
  subst n
  have h : pack a.length a = a.get := by
    funext i
    simp [pack]
  rw [h, List.ofFn_get]

theorem strong {m : SpirParameters} {L : ℕ} (b : SpirProtocol m L)
    (hK : 2 ≤ m.K) (hN : 2 ≤ m.N) (hp : Private b) (hc : ZeroError b) (k : Fin m.K) :
    (m.N : ℝ) * ((m.ell k * L : ℕ) : ℝ) ≤ ((m.N : ℝ) - 1) * (b.download : ℝ) ∧
    (m.p:ℝ≥0∞)^(m.ell k * L) * (∑' s, b.sharedSeed s ^ m.N) ≤ 1 := by
  classical
  obtain ⟨h,hh⟩ := b.userSeed.support_nonempty
  let d := fun i => b.format i (b.query k h i)
  let Y := fun i => Fin (d i) → ZMod m.p
  let f := fun (x : Message m L k) (s : ℕ) (i : Fin m.N) =>
    pack (d i) (answers b k h (db k x) s i)
  let g := fun a : (∀ i, Y i) => b.decode k h (b.query k h) (fun i => List.ofFn (a i))
  have hd (x : Message m L k) (s : ℕ) (hs : s ∈ b.sharedSeed.support) : g (f x s) = x := by
    have eq : (fun i => List.ofFn (f x s i)) = answers b k h (db k x) s := by
      funext i
      exact pack_ok _ (b.answer_length i (b.query k h i) (db k x) s)
    unfold g
    rw [eq, dec b hc k _ hh hs]
    simp [db]
  have hm (x : Message m L k) (i : Fin m.N) :
      b.sharedSeed.map (fun s => f x s i) = b.sharedSeed.map (fun s => f 0 s i) := by
    have hq := congrArg (fun q : PMF (List (ZMod m.p)) => q.map (pack (d i)))
      (marginal b hc hp hK k hh i x 0)
    simpa only [PMF.map_comp, Function.comp_def] using hq
  have hcard : Fintype.card (Message m L k) = m.p ^ (m.ell k * L) := by
    simp [Message, ZMod.card]
  constructor
  · have per (i : Fin m.N) : m.ell k * L + d i ≤ ∑ j, d j := by
      have hx := erased_card (Y := Y) b.sharedSeed f g 0 hd hm i
      have hy (j : Fin m.N) : Fintype.card (Y j) = m.p ^ d j := by
        simp [Y, ZMod.card]
      simp only [hcard, hy, Finset.prod_pow_eq_pow_sum,
        Nat.pow_le_pow_iff_right m.prime.one_lt] at hx
      rw [Fintype.sum_eq_add_sum_compl i d, Finset.sum_subtype (p := fun j => j ≠ i)
        ({i}ᶜ : Finset (Fin m.N)) (by simp)]
      omega
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at sum
    have bound : (∑ j, d j) ≤ b.download := b.download_bound k h hh
    have realSum : (m.N:ℝ) * ((m.ell k * L : ℕ):ℝ) + ((∑ j, d j : ℕ):ℝ) ≤
        (m.N:ℝ) * ((∑ j, d j : ℕ):ℝ) := by exact_mod_cast sum
    have realBound : ((∑ j, d j : ℕ):ℝ) ≤ (b.download:ℝ) := by exact_mod_cast bound
    have hn : (2:ℝ) ≤ m.N := by exact_mod_cast hN
    nlinarith
  · have hr := collision (Y := Y) b.sharedSeed f g 0 (by omega) hd hm
    rwa [hcard, Nat.cast_pow] at hr
end Converse

theorem solution {m : SpirParameters} {L : ℕ} (b : SpirProtocol m L)
    (hK : 2 ≤ m.K) (hN : 2 ≤ m.N) (hprivate : Private b) (hcorrect : ZeroError b) :
    ∀ k, (m.N : ℝ) * ((m.ell k * L : ℕ) : ℝ) ≤
      ((m.N : ℝ) - 1) * (b.download : ℝ) ∧
      ENNReal.ofReal (((m.ell k * L : ℕ) : ℝ) / ((m.N : ℝ) - 1)) ≤
        spirEntropy m.p b.sharedSeed := by
  intro k
  obtain ⟨hd,hr⟩ := Converse.strong b hK hN hprivate hcorrect k
  exact ⟨hd, Converse.entropy_of_power _ m.prime.one_lt hN hr⟩

#print axioms Converse.strong
#print axioms solution
