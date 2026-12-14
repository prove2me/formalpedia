-- Prove2me | solution 1 for PauliPureTomo.claim_7
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T23:56:32.899135+00:00
-- url     : https://prove2.me/submissions/fbc39cb4-2d98-4d8a-8530-46277368a408

import Mathlib
import Definitions.hex_cd.hex_c2.Def_PauliPureTomo_QueryAlg
import Definitions.hex_20.hex_90.Def_PauliPureTomo_IsRegularizedOn

set_option autoImplicit false
open PauliPureTomo
noncomputable section
namespace NoisyValley

-- One adaptive query followed by a fixed-length continuation.
def ask (x : ℝ) (n : ℕ) (k : ℝ → QueryAlg) : QueryAlg where
  numQueries := n + 1
  next := fun s => match s with
    | [] => x
    | b :: t => (k b).next t
  output := fun s => match s with
    | [] => x
    | b :: t => (k b).output t

def shift (a : ℕ → ℝ) : ℕ → ℝ := fun i => a (i + 1)

lemma tail_map (a : ℕ → ℝ) (n : ℕ) :
    (List.range (n + 1)).map a = a 0 :: (List.range n).map (shift a) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

lemma peel {x η : ℝ} {n : ℕ} {k : ℝ → QueryAlg} {a : ℕ → ℝ} {g : ℝ → ℝ} {I : Set ℝ}
    (ha : (ask x n k).Admissible g I η a) (hx : x ∈ I)
    (hk : (k (a 0)).numQueries = n) :
    |a 0 - g x| ≤ η ∧ (k (a 0)).Admissible g I η (shift a) ∧
    (ask x n k).result a = (k (a 0)).result (shift a) := by
  refine ⟨ha 0 (Nat.zero_lt_succ n) hx, ?_, ?_⟩
  · intro i hi hi'
    rw [hk] at hi
    have h := ha (i+1) (Nat.succ_lt_succ hi)
    rw [QueryAlg.point, tail_map] at h
    exact h hi'
  · simp only [QueryAlg.result, ask, tail_map, hk]

-- A resolved comparison rules out one outer quarter. With no such
-- comparison all three values are close and further answers can be ignored.
def search (η : ℝ) : ℕ → ℝ → ℝ → QueryAlg
  | 0, l, _ => ⟨0, fun _ => l, fun _ => l⟩
  | n + 1, l, r =>
    let x := l + (r - l) / 4
    let y := l + (r - l) / 2
    let z := l + 3 * (r - l) / 4
    ask x (3*n+2) fun b =>
    ask y (3*n+1) fun c =>
    ask z (3*n) fun d =>
      if c + 2*η < b ∨ d + 2*η < c then search η n x r
      else if b + 2*η < c ∨ c + 2*η < d then search η n l z
      else ⟨3*n, fun _ => y, fun _ => y⟩

lemma count (η : ℝ) (n : ℕ) (l r : ℝ) : (search η n l r).numQueries = 3*n := by
  cases n with
  | zero => simp [search]
  | succ n => rw [search]; change 3*n+2+1 = 3*(n+1); omega

lemma small_range (p q r : ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hp : |p-q| ≤ 4*η) (hr : |q-r| ≤ 4*η) :
    max (max p q) r - min (min p q) r ≤ 8*η := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hp
  obtain ⟨h₃,h₄⟩ := abs_le.mp hr
  have hmax : max (max p q) r ≤ q + 4*η :=
    max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hmin : q - 4*η ≤ min (min p q) r :=
    le_min (le_min (by linarith) (by linarith)) (by linarith)
  linarith

lemma correct (η : ℝ) (hη : 0 < η) (I : Set ℝ) (g : ℝ → ℝ)
    (hreg : IsRegularizedOn 16 g I) (hlip : LipschitzOnWith 10 g I)
    (m : ℝ) (hleft : AntitoneOn g (I ∩ Set.Iic m)) (hright : MonotoneOn g (I ∩ Set.Ici m))
    (n : ℕ) (l r : ℝ) (hs : Set.Icc l r ⊆ I) (hm : m ∈ Set.Icc l r)
    (a : ℕ → ℝ) (ha : (search η n l r).Admissible g I η a) :
    (search η n l r).result a ∈ I ∧
    g ((search η n l r).result a) ≤ g m + max (128*η) (10*(3/4 : ℝ)^n*(r-l)) := by
  induction n generalizing l r a with
  | zero =>
    have hl := hs (Set.left_mem_Icc.mpr (hm.1.trans hm.2))
    have h := hlip.dist_le_mul l hl m (hs hm)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hm.1)] at h
    norm_num at h
    change l ∈ I ∧ g l ≤ _
    refine ⟨hl, ?_⟩
    have h' := (le_abs_self _).trans h
    have ht : 10 * (3/4 : ℝ)^0 * (r-l) ≤ max (128*η) (10*(3/4 : ℝ)^0*(r-l)) := le_max_right _ _
    linarith [hm.2]
  | succ n ih =>
    let x := l + (r-l)/4
    let y := l + (r-l)/2
    let z := l + 3*(r-l)/4
    have hlr := hm.1.trans hm.2
    have hlx : l ≤ x := by dsimp [x]; linarith
    have hxy : x ≤ y := by dsimp [x,y]; linarith
    have hyz : y ≤ z := by dsimp [y,z]; linarith
    have hzr : z ≤ r := by dsimp [z]; linarith
    have hx := hs (show x ∈ Set.Icc l r from ⟨hlx, hxy.trans (hyz.trans hzr)⟩)
    have hy' : y ∈ Set.Icc l r := ⟨hlx.trans hxy, hyz.trans hzr⟩
    have hy := hs hy'
    have hz := hs (show z ∈ Set.Icc l r from ⟨hlx.trans (hxy.trans hyz), hzr⟩)
    rw [search] at ha ⊢
    obtain ⟨hb,hb',eb⟩ := peel ha hx rfl
    obtain ⟨hc,hc',ec⟩ := peel hb' hy rfl
    obtain ⟨hd,hd',ed⟩ := peel hc' hz (by split_ifs <;> first | exact count .. | rfl)
    rw [eb,ec,ed]
    change |a 0 - g x| ≤ η at hb
    change |a 1 - g y| ≤ η at hc
    change |a 2 - g z| ≤ η at hd
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
    obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
    obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
    simp only [shift, Nat.reduceAdd] at hd' ⊢
    by_cases h : a 1 + 2 * η < a 0 ∨ a 2 + 2 * η < a 1
    · erw [if_pos h] at hd' ⊢
      have hxm : x ≤ m := by
        by_contra! hmx
        have h₁ := hright (show x ∈ I ∩ Set.Ici m from ⟨hx,hmx.le⟩)
          ⟨hy,hmx.le.trans hxy⟩ hxy
        have h₂ := hright (show y ∈ I ∩ Set.Ici m from ⟨hy,hmx.le.trans hxy⟩)
          ⟨hz,hmx.le.trans (hxy.trans hyz)⟩ hyz
        rcases h with h | h <;> linarith
      have he : 10 * (3/4 : ℝ)^(n+1) * (r-l) = 10 * (3/4 : ℝ)^n * (r-x) := by
        dsimp [x]; ring
      rw [he]
      exact ih x r (fun _ hq => hs ⟨hlx.trans hq.1,hq.2⟩) ⟨hxm,hm.2⟩ _ hd'
    erw [if_neg h] at hd' ⊢
    by_cases h' : a 0 + 2 * η < a 1 ∨ a 1 + 2 * η < a 2
    · erw [if_pos h'] at hd' ⊢
      have hmz : m ≤ z := by
        by_contra! hzm
        have h₁ := hleft (show x ∈ I ∩ Set.Iic m from ⟨hx,(hxy.trans hyz).trans hzm.le⟩)
          ⟨hy,hyz.trans hzm.le⟩ hxy
        have h₂ := hleft (show y ∈ I ∩ Set.Iic m from ⟨hy,hyz.trans hzm.le⟩)
          ⟨hz,hzm.le⟩ hyz
        rcases h' with h' | h' <;> linarith
      have he : 10 * (3/4 : ℝ)^(n+1) * (r-l) = 10 * (3/4 : ℝ)^n * (z-l) := by
        dsimp [z]; ring
      rw [he]
      exact ih l z (fun _ hq => hs ⟨hq.1,hq.2.trans hzr⟩) ⟨hm.1,hmz⟩ _ hd'
    · erw [if_neg h']
      change y ∈ I ∧ g y ≤ _
      refine ⟨hy, ?_⟩
      push Not at h h'
      have hp : |g x - g y| ≤ 4*η := abs_le.mpr ⟨by linarith [h'.1], by linarith [h.1]⟩
      have hq : |g y - g z| ≤ 4*η := abs_le.mpr ⟨by linarith [h'.2], by linarith [h.2]⟩
      have ho : osc3 g l (r-l) ≤ 8*η := small_range _ _ _ _ hη.le hp hq
      have he := hreg l (r-l) (sub_nonneg.mpr hlr)
      rw [show l+(r-l) = r by ring] at he
      apply le_trans _ (add_le_add_right (le_max_left _ _) _)
      linarith [he hs y hy' m hm]

lemma shrink (η : ℝ) (hη : 0 < η) :
    ∃ n : ℕ, ((3*n : ℕ) : ℝ) ≤ 128 * (1 + Real.log (1 + 1 / η)) ∧
      (3/4 : ℝ)^n ≤ η := by
  let t := Real.log (1 + 1 / η)
  have ht : 0 ≤ t := Real.log_nonneg (by simp [hη.le])
  let n := ⌈4*t⌉₊
  refine ⟨n, ?_, ?_⟩
  · push_cast
    change 3 * (↑n : ℝ) ≤ 128 * (1 + t)
    have hn : (n : ℝ) < 4*t+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  · have hn : 4*t ≤ (n : ℝ) := Nat.le_ceil _
    calc
      (3/4 : ℝ)^n ≤ Real.exp (-(1/4)) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1/4))]) _
      _ = Real.exp ((n : ℝ) * (-(1/4))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ η := by
        rw [Real.exp_neg, show Real.exp t = 1 + 1 / η from Real.exp_log (by positivity),
          inv_le_iff_one_le_mul₀ (by positivity)]
        field_simp
        linarith

end NoisyValley

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ L R η : ℝ, L ≤ R → R - L ≤ 10 → 0 < η →
      ∃ A : QueryAlg, (A.numQueries : ℝ) ≤ C * (1 + Real.log (1 + 1 / η)) ∧
        ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc L R) → IsValleyOn g (Set.Icc L R) →
          IsRegularizedOn 16 g (Set.Icc L R) → LipschitzOnWith 10 g (Set.Icc L R) →
          ∀ a : ℕ → ℝ, A.Admissible g (Set.Icc L R) η a →
            A.result a ∈ Set.Icc L R ∧
              g (A.result a) ≤ sInf (g '' Set.Icc L R) + C * η := by
  refine ⟨128, by norm_num, ?_⟩
  intro L R η hLR hlen hη
  obtain ⟨n,hn,hn'⟩ := NoisyValley.shrink η hη
  refine ⟨NoisyValley.search η n L R, by rwa [NoisyValley.count], ?_⟩
  rintro g _ ⟨m,hm,hleft,hright⟩ hreg hlip a ha
  have hmin : IsLeast (g '' Set.Icc L R) (g m) := by
    refine ⟨⟨m,hm,rfl⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rcases le_total x m with h | h
    · exact hleft ⟨hx,h⟩ ⟨hm,le_refl m⟩ h
    · exact hright ⟨hm,le_refl m⟩ ⟨hx,h⟩ h
  rw [hmin.csInf_eq]
  obtain ⟨hI,hb⟩ := NoisyValley.correct η hη _ g hreg hlip m hleft hright n L R
    Set.Subset.rfl hm a ha
  refine ⟨hI, hb.trans (add_le_add_right (max_le le_rfl ?_) _)⟩
  have ht := mul_le_mul hn' hlen (sub_nonneg.mpr hLR) hη.le
  linarith
