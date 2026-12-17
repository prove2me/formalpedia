-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P14.spir_finiteCapacity
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:33:52.091948+00:00
-- url     : https://prove2.me/submissions/f6422184-8a57-4ec1-bcf3-65033db1f494

import Definitions.hex_bd.hex_63.Def_QAlgorithms_Papers_Independent_Next46_P14
import Mathlib
/-
QAlgorithms.Papers.Independent.Next46.P14.spir_finiteCapacity
b4c78738-d9cb-4d92-bd30-d2ccd3a59d17

Put t = ceil(L/(N−1)). The zero-error converse below forces D ≥ L+t and,
since shared entropy is integral here, H_p(S) ≥ t. Hence no positive rate
is possible below budget t/L.

For achievability, place one baseline symbol in each of t rows at server
zero. Inject L data positions into the remaining (N−1)t cells. The user
chooses a uniform function H from databases to t-vectors. Each server gets
H translated by a function which inserts the requested coordinates in
that server's data cells. Servers evaluate at the actual database W, add
the same uniform t-vector S, and send only their occupied cells. Subtract
the baseline in each row to recover the selected data exactly. There are
L+t transmitted symbols even when the final row is incomplete.

For each server, translation permutes the uniform function space, proving
privacy even with the database and shared seed in its view. For the user,
condition on H and W. Replacing H(W)+S by a fresh uniform vector simulates
all answers given only H and the desired message. Splitting the uniform
database at that message proves independence from all remaining messages
jointly. The encoded uniform pad has entropy exactly t. This establishes
the claimed supremum including equality at the budget threshold.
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

theorem zero_error_aux {m : SpirParameters} {L : ℕ} (b : SpirProtocol m L)
    (hK : 2 ≤ m.K) (hN : 2 ≤ m.N) (hprivate : Private b) (hcorrect : ZeroError b) :
    ∀ k, (m.N : ℝ) * ((m.ell k * L : ℕ) : ℝ) ≤
      ((m.N : ℝ) - 1) * (b.download : ℝ) ∧
      ENNReal.ofReal (((m.ell k * L : ℕ) : ℝ) / ((m.N : ℝ) - 1)) ≤
        spirEntropy m.p b.sharedSeed := by
  intro k
  obtain ⟨hd,hr⟩ := Converse.strong b hK hN hprivate hcorrect k
  exact ⟨hd, Converse.entropy_of_power _ m.prime.one_lt hN hr⟩


noncomputable section
open scoped ENNReal NNReal Topology
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode

variable {A B : Type}

def enc [Fintype A] (x : A) : ℕ := (Fintype.equivFin A x).val
def unpack (A : Type) [Fintype A] [Nonempty A] : ℕ → A := Function.invFun enc
lemma enc_inj [Fintype A] : Function.Injective (enc (A := A)) :=
  Fin.val_injective.comp (Fintype.equivFin A).injective
@[simp] lemma unpack_enc [Fintype A] [Nonempty A] (x : A) : unpack A (enc x) = x :=
  Function.leftInverse_invFun enc_inj x

abbrev U (A : Type) [Fintype A] [Nonempty A] := PMF.uniformOfFintype A
def seed (A : Type) [Fintype A] [Nonempty A] : PMF ℕ := (U A).map enc

lemma seed_at [Fintype A] [Nonempty A] (x : A) :
    seed A (enc x) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  unfold seed
  rw [PMF.map_apply, tsum_eq_single x]
  · simp [U]
  · intro y hy
    exact if_neg (fun h => hy (enc_inj h).symm)

lemma uniform_equiv [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A ≃ B) :
    (U A).map e = U B := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [U, Fintype.card_congr e]
  · intro x hx
    exact if_neg (fun h => hx (by rw [h, e.symm_apply_apply]))

lemma uniform_bind [Fintype A] [Nonempty A] (e : A ≃ A) (f : A → PMF B) :
    ((U A).bind fun x => f (e x)) = (U A).bind f := by
  simpa only [PMF.bind_map, Function.comp_def] using congrArg (fun p : PMF A => p.bind f)
    (uniform_equiv e)

lemma prod_uniform [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    U (A × B) = ((U A).bind fun x => (U B).map fun y => (x,y)) := by
  classical
  ext ⟨x,y⟩
  rw [PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp [U, Fintype.card_prod, ENNReal.mul_inv]
    · intro b hb
      simp [Ne.symm hb]
  · intro a ha
    simp [PMF.map_apply, Ne.symm ha]

end SPIRCode

end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode
variable {m : SpirParameters} {L t q : ℕ}

abbrev Pad (m : SpirParameters) (t : ℕ) := Fin t → ZMod m.p
abbrev Mask (m : SpirParameters) (L t : ℕ) := Messages m L → Pad m t

structure Layout (m : SpirParameters) (L t q : ℕ) where
  pos : Fin t ⊕ Fin q ↪ Fin m.N × Fin t
  base : ∀ j, (pos (.inl j)).2 = j
  slot : ∀ k, Fin (m.ell k * L) ↪ Fin q

lemma layout_exists (h : q ≤ (m.N - 1) * t) (hs : ∀ k, m.ell k * L ≤ q) :
    Nonempty (Layout m L t q) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin q) (β := Fin (m.N - 1) × Fin t) (by simpa using h)
  let f : Fin t ⊕ Fin q → Fin m.N × Fin t := Sum.elim
    (fun j => (⟨0,m.N_pos⟩,j))
    (fun x => (⟨(e x).1.val + 1, by have := (e x).1.isLt; omega⟩, (e x).2))
  have hf : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y <;> simp [f, Fin.ext_iff] at hxy ⊢
    · exact hxy
    · exact congrArg Fin.val <| e.injective (Prod.ext (Fin.ext hxy.1) (Fin.ext hxy.2))
  exact ⟨⟨⟨f,hf⟩, fun _ => rfl, fun k => Fin.castLEEmb (hs k)⟩⟩

namespace Layout
variable (a : Layout m L t q)
abbrev dest (g : Fin t ⊕ Fin q) := (a.pos g).1
abbrev Fiber (i : Fin m.N) := {g // a.dest g = i}
def lab (k : Fin m.K) (x : Message m L k) : Fin t ⊕ Fin q → ZMod m.p :=
  Sum.elim 0 (Function.extend (a.slot k) x 0)
def shift (k : Fin m.K) (i : Fin m.N) : Mask m L t :=
  fun w j => Function.extend a.pos (a.lab k (w k)) 0 (i,j)
def emit (i : Fin m.N) (v : Fin t ⊕ Fin q → ZMod m.p) :=
  List.ofFn fun j => v ((Fintype.equivFin (a.Fiber i)).symm j).val
def read (ans : Fin m.N → List (ZMod m.p)) (g : Fin t ⊕ Fin q) : ZMod m.p :=
  Function.invFun (@List.ofFn (ZMod m.p) (Fintype.card (a.Fiber (a.dest g))))
    (ans (a.dest g)) (Fintype.equivFin _ (⟨g,rfl⟩ : a.Fiber (a.dest g)))

lemma read_emit (v : Fin t ⊕ Fin q → ZMod m.p) (g : Fin t ⊕ Fin q) :
    a.read (fun i => a.emit i v) g = v g := by
  unfold read emit
  rw [Function.leftInverse_invFun List.ofFn_injective, Equiv.symm_apply_apply]

def transcript (k : Fin m.K) (x : Message m L k) (r : Pad m t) :=
  fun i => a.emit i fun g => r (a.pos g).2 + a.lab k x g
def recover (k : Fin m.K) (ans : Fin m.N → List (ZMod m.p)) : Message m L k :=
  fun j => let g := Sum.inr (a.slot k j)
           a.read ans g - a.read ans (.inl (a.pos g).2)
lemma recover_ok (k : Fin m.K) (x : Message m L k) (r : Pad m t) :
    a.recover k (a.transcript k x r) = x := by
  funext j
  unfold transcript
  simp [recover,read_emit,a.base,lab,(a.slot k).injective.extend_apply]

lemma count : (∑ i, Fintype.card (a.Fiber i)) = t + q := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv a.dest)]
  simp

def protocol (hL : 0 < L) : SpirProtocol m L where
  length_pos := hL
  userSeed := seed (Mask m L t)
  sharedSeed := seed (Pad m t)
  query k h i := enc (unpack (Mask m L t) h + a.shift k i)
  format i _ := Fintype.card (a.Fiber i)
  answer i c w s := a.emit i fun g =>
    (unpack (Mask m L t) c w + unpack (Pad m t) s) (a.pos g).2
  answer_length := by intros; simp [emit]
  decode k _ _ := a.recover k
  download := t + q
  download_bound := fun _ _ _ => a.count.le
  download_attained := by
    obtain ⟨h,hh⟩ := (seed (Mask m L t)).support_nonempty
    exact ⟨⟨0,m.K_pos⟩,h,hh,a.count⟩
end Layout
end SPIRCode

end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode
variable {m : SpirParameters} {L t q : ℕ}

lemma pad_entropy (m : SpirParameters) (t : ℕ) :
    spirEntropy m.p (seed (Pad m t)) = t := by
  let P := seed (Pad m t)
  have hlog : 0 < Real.log (m.p:ℝ) := Real.log_pos (by exact_mod_cast m.prime.one_lt)
  have point (n : ℕ) :
      ENNReal.ofReal (-(P n).toReal * Real.log (P n).toReal / Real.log (m.p:ℝ)) =
        P n * t := by
    by_cases hn : n ∈ P.support
    · obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff enc (U (Pad m t)) n).mp hn
      have h1 : Real.log (P (enc x)).toReal = -(t * Real.log (m.p:ℝ)) := by
        unfold P
        rw [seed_at, ENNReal.toReal_inv, Real.log_inv]
        simp [Pad,ZMod.card,Real.log_pow]
      rw [h1, neg_mul_neg, ← mul_assoc, mul_div_cancel_right₀ _ hlog.ne',
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top _),
        ENNReal.ofReal_natCast]
    · simp [(P.apply_eq_zero_iff n).mpr hn]
  unfold spirEntropy
  unfold P at point
  simp_rw [point, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

namespace Layout
variable (a : Layout m L t q) (hL : 0 < L)
lemma law {B : Type} (f : Messages m L × ℕ × ℕ → B) :
    (dataLaw (a.protocol hL)).map f = ((U (Messages m L)).bind fun w =>
      (U (Mask m L t)).bind fun H => (U (Pad m t)).map fun S => f (w,enc H,enc S)) := by
  simp only [dataLaw,protocol,seed,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,U]

lemma actual (k : Fin m.K) (w : Messages m L) (H : Mask m L t) (S : Pad m t) :
    (fun i => observedAnswer (a.protocol hL) k i (w,enc H,enc S)) =
      a.transcript k (w k) (H w + S) := by
  funext i
  simp only [observedAnswer, protocol, unpack_enc, transcript, emit]
  apply congrArg List.ofFn
  funext j
  let g := (Fintype.equivFin (a.Fiber i)).symm j
  have hg : (i,(a.pos g.val).2) = a.pos g.val := Prod.ext g.property.symm rfl
  simp only [Pi.add_apply,shift]
  dsimp [g] at hg
  rw [hg, a.pos.injective.extend_apply]
  abel

lemma correct : ZeroError (a.protocol hL) := by
  intro k
  unfold errorProbability
  rw [law]
  have hv (w : Messages m L) (H : Mask m L t) (S : Pad m t) :
      (a.protocol hL).decode k (enc H) ((a.protocol hL).query k (enc H))
        (fun i => observedAnswer (a.protocol hL) k i (w,enc H,enc S)) = w k := by
    rw [actual]
    exact a.recover_ok k _ _
  simp only [hv,ne_eq,not_true_eq_false,decide_false]
  change (((U _).bind fun _ : Messages m L => (U _).bind fun _ : Mask m L t =>
    (U (Pad m t)).map (Function.const _ false)) true).toReal = 0
  simp [PMF.map_const,PMF.bind_const]

lemma private_user : UserPrivate (a.protocol hL) := by
  intro k l i
  rw [law, law]
  apply congrArg (PMF.bind _)
  funext w
  let f := fun H : Mask m L t => (U (Pad m t)).map fun S =>
    (enc H,a.emit i (fun g => (H w + S) (a.pos g).2),w,enc S)
  simp only [serverView,observedAnswer,protocol,unpack_enc]
  exact (uniform_bind (Equiv.addRight (a.shift k i)) f).trans
    (uniform_bind (Equiv.addRight (a.shift l i)) f).symm
end Layout
end SPIRCode

end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode
variable {A B C D : Type}

def pairLaw (p : PMF A) (r : PMF B) :=
  p.bind fun x => r.map fun y => (x,y)
lemma factor (p : PMF A) (r : PMF B) (s : PMF C) (X : C → A) (Y : C → B)
    (h : s.map (fun x => (X x,Y x)) = pairLaw p r) : Independent s X Y := by
  have h₁ := congrArg (fun u : PMF (A × B) => u.map Prod.fst) h
  have h₂ := congrArg (fun u : PMF (A × B) => u.map Prod.snd) h
  have const {E F : Type} (q : PMF E) (x : F) :
      q.map (fun _ => x) = PMF.pure x := PMF.map_const _ _
  simp only [pairLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,const,PMF.bind_pure] at h₁
  simp only [pairLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,
    PMF.bind_const] at h₂
  intro a b
  rw [h,h₁,h₂]
  unfold pairLaw
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro y hy
      simp [Ne.symm hy]
  · intro x hx
    simp [PMF.map_apply,Ne.symm hx]

lemma split_uniform [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] (e : C ≃ A × B) (K : A → PMF D) :
    ((U C).bind fun w => (K (e w).1).map fun y => ((e w).2,y)) =
      pairLaw (U B) ((U A).bind K) := by
  let f := fun z : A × B => (K z.1).map fun y => (z.2,y)
  change (U C).bind (f ∘ e) = _
  rw [← PMF.bind_map, uniform_equiv, prod_uniform, PMF.bind_bind]
  simp only [PMF.bind_map, f, Function.comp_def, pairLaw, PMF.map_bind]
  exact PMF.bind_comm _ _ (fun x v => (K x).map fun y => (v,y))
end SPIRCode

end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode.Layout
variable {m : SpirParameters} {L t q : ℕ} (a : Layout m L t q) (hL : 0 < L)

def sim (k : Fin m.K) (x : Message m L k) (H : Mask m L t) (R : Pad m t) :=
  ((a.protocol hL).query k (enc H), a.transcript k x R, enc H)
def kernel (k : Fin m.K) (x : Message m L k) :=
  (U (Mask m L t)).bind fun H => (U (Pad m t)).map (a.sim hL k x H)

lemma private_db : DatabasePrivate (a.protocol hL) := by
  intro k
  let e := Equiv.piSplitAt k (Message m L)
  apply factor (U ((j : {j : Fin m.K // j ≠ k}) → Message m L j.val))
    ((U (Message m L k)).bind (a.kernel hL k))
  rw [law, ← split_uniform e (a.kernel hL k)]
  apply congrArg (PMF.bind _)
  funext w
  unfold kernel
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext H
  let f := fun r => ((e w).2, a.sim hL k (w k) H r)
  have h := congrArg (fun p : PMF (Pad m t) => p.map f)
    (uniform_equiv (Equiv.addLeft (H w)))
  simp only [PMF.map_comp,Function.comp_def] at h ⊢
  simp only [userView, actual]
  exact h

end SPIRCode.Layout

end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14 SPIRCode
theorem solution (m : SpirParameters) (hK : 2 ≤ m.K) (hN : 2 ≤ m.N)
    (hequal : ∀ k, m.ell k = 1) (L : ℕ) (hL : 0 < L) (rho : ℝ) (hrho : 0 ≤ rho) :
    spirFiniteCapacity m L rho =
      if (⌈(L : ℝ) / ((m.N : ℝ) - 1)⌉₊ : ℝ) / (L : ℝ) ≤ rho then
        ENNReal.ofReal ((L : ℝ) / (⌈(L : ℝ) / (1 - 1 / (m.N : ℝ))⌉₊ : ℝ))
      else 0 := by
  let k : Fin m.K := ⟨0,m.K_pos⟩
  have hmax : largestMultiplier m = 1 := by
    apply le_antisymm (Finset.sup_le (fun i _ => (hequal i).le))
    exact (hequal k).ge.trans (Finset.le_sup (f := m.ell) (Finset.mem_univ k))
  have hnr : (2 : ℝ) ≤ m.N := by exact_mod_cast hN
  have hn : (0:ℝ) < m.N - 1 := by linarith
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  let t := ⌈(L : ℝ) / ((m.N : ℝ) - 1)⌉₊
  have hceil : ⌈(L : ℝ) / (1 - 1 / (m.N : ℝ))⌉₊ = t + L := by
    have hh : (L : ℝ) / (1 - 1 / (m.N : ℝ)) = L / ((m.N : ℝ) - 1) + L := by
      have nz : (m.N:ℝ) ≠ 0 := by linarith
      have hsub : 1 - 1 / (m.N:ℝ) = (m.N - 1 : ℝ) / m.N := by field_simp
      rw [hsub]
      field_simp
      ring
    rw [hh, Nat.ceil_add_natCast (by positivity)]
  rw [hceil]
  unfold spirFiniteCapacity
  apply le_antisymm
  · apply iSup_le
    intro b
    split
    · next hob =>
        obtain ⟨hp,hc,hb,s,hs⟩ := hob
        obtain ⟨hd,hr⟩ := zero_error_aux b hK hN hp hc k
        simp only [hequal, one_mul] at hd hr
        unfold WithinBudget at hb
        rw [hmax,mul_one,hs,← ENNReal.ofReal_natCast] at hb
        rw [hs,← ENNReal.ofReal_natCast] at hr
        have hts : t ≤ s := Nat.ceil_le.mpr
          ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hr)
        have ht : (t:ℝ) / L ≤ rho := (div_le_iff₀ hl).mpr
          ((Nat.cast_le.mpr hts).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb))
        rw [if_pos ht]
        apply ENNReal.ofReal_le_ofReal
        have hld : L ≤ b.download := by
          have h : (L:ℝ) ≤ b.download := by
            apply le_of_mul_le_mul_left _ hn
            nlinarith
          exact_mod_cast h
        have htd : t ≤ b.download - L := by
          apply Nat.ceil_le.mpr
          rw [Nat.cast_sub hld, div_le_iff₀ hn]
          nlinarith
        exact div_le_div_of_nonneg_left hl.le (by positivity)
          (Nat.cast_le.mpr (by omega))
    · exact bot_le
  · split
    · next ht =>
        have hsize : L ≤ (m.N - 1) * t := by
          have h : (L:ℝ) ≤ (((m.N - 1 : ℕ):ℝ)) * (t:ℝ) := by
            rw [Nat.cast_sub (by omega),Nat.cast_one,mul_comm]
            exact (div_le_iff₀ hn).mp (Nat.le_ceil _)
          exact_mod_cast h
        obtain ⟨a⟩ := layout_exists (m := m) (L := L) hsize (by simp [hequal])
        have he : spirEntropy m.p (a.protocol hL).sharedSeed = (t:ℝ≥0∞) :=
          pad_entropy m t
        have hb : WithinBudget (a.protocol hL) rho := by
          unfold WithinBudget
          rw [he,hmax,mul_one,← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hl).mp ht)
        apply le_iSup_of_le (a.protocol hL)
        rw [if_pos ⟨⟨a.private_user hL,a.private_db hL⟩,a.correct hL,hb,t,he⟩]
        exact le_rfl
    · exact bot_le

end
