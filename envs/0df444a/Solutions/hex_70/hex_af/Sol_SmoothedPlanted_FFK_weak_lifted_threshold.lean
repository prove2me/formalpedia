-- Prove2me | solution 1 for SmoothedPlanted.FFK.weak_lifted_threshold
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T04:38:18.816867+00:00
-- url     : https://prove2.me/submissions/a7e3f5b6-bcc2-442f-a734-cb766e682317
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8d.hex_61.Thm_SmoothedPlanted_FFK_lifted_update_trace
import Definitions.hex_17.hex_08.Def_SmoothedPlanted_FFK_SuccessEvent
import Definitions.hex_a6.hex_8c.Def_SmoothedPlanted_FFK_Incompatibility

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section
open SmoothedPlanted.FFK Matrix Finset
namespace Descent

variable {I : Type} [Fintype I]
def potential (X Y : Gram I) : ℝ :=
  ∑ i, ∑ j, (Y (some i) (some j) - X (some i) (some j))^2
def gain (X Y : Gram I) (D : Matrix I I ℝ) : ℝ :=
  ∑ i, ∑ j, D i j * (Y (some i) (some j) - X (some i) (some j))

lemma change_sq (X Z Y : Gram I) (D : Matrix I I ℝ) (a : ℝ)
    (hz : ∀ i j, Z (some i) (some j) = X (some i) (some j) + a * D i j) :
    potential Z Y = potential X Y - 2*a*gain X Y D + a^2*(∑ i, ∑ j, (D i j)^2) := by
  simp only [potential,gain,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hz]
  ring

lemma sum_bound (f : I → I → ℝ) (b : ℝ) (h : ∀ i j, f i j ≤ b) :
    (∑ i, ∑ j, f i j) ≤ (Fintype.card I : ℝ)^2*b := by
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, b :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by simp [sq,mul_assoc]

lemma progress (X Z Y : Gram I) (D : Matrix I I ℝ) (H L : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hc : (Fintype.card I : ℝ)^2*16 ≤ H)
    (hd : ∀ i j, |D i j| ≤ 4)
    (hz : ∀ i j, Z (some i) (some j) = X (some i) (some j) + (H*L)⁻¹ * D i j)
    (hg : L⁻¹ ≤ gain X Y D) :
    potential Z Y + (H * L^2)⁻¹ ≤ potential X Y := by
  have hb : (∑ i, ∑ j, (D i j)^2) ≤ H := by
    apply le_trans _ hc
    apply sum_bound
    intro i j
    nlinarith [sq_abs (D i j),hd i j,abs_nonneg (D i j)]
  rw [change_sq X Z Y D _ hz]
  have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*(H*L)⁻¹ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg ((H*L)⁻¹))
  have eq : 2*(H*L)⁻¹ * L⁻¹ = ((H*L)⁻¹)^2 * H + (H*L^2)⁻¹ := by
    field_simp
    ring
  linarith

lemma telescope {N : ℕ} (X : ℕ → Gram I) (Y : Gram I) (γ : ℝ)
    (h : ∀ t < N, potential (X (t+1)) Y + γ ≤ potential (X t) Y) :
    N * γ ≤ potential (X 0) Y := by
  have hh : ∑ _t ∈ range N, γ ≤
      ∑ t ∈ range N, (potential (X t) Y - potential (X (t+1)) Y) := by
    apply sum_le_sum
    intro t ht
    linarith [h t (mem_range.mp ht)]
  rw [sum_range_sub' (fun t => potential (X t) Y),sum_const,card_range,nsmul_eq_mul] at hh
  have hz : 0 ≤ potential (X N) Y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

abbrev Lit (n q : ℕ) := Fin n × Fin q

lemma initial_bound {n q k : ℕ} {G : SimpleGraph (Lit n q)} {B : ℝ}
    (hk : k ≤ n) (X Y : Gram (Lit n q)) (hx : ∀ i j, X (some i) (some j) = 0)
    (hy : liftedFeasible G k B Y) :
    potential X Y ≤ ((n:ℝ)*q)^2 * ((n:ℝ)^2+1)^2 := by
  classical
  obtain ⟨⟨_,_,_,hn,hoff,_⟩,hcap⟩ := hy
  have hb (i j : Lit n q) : Y (some i) (some j) ≤ (n:ℝ)^2+1 := by
    by_cases h : i = j
    · subst j
      have hi : Y (some i) (some i) ≤ variableMass Y i.1 :=
        single_le_sum (f := fun a => Y (some (i.1,a)) (some (i.1,a)))
          (fun _ _ => hn _ _) (mem_univ i.2)
      linarith [hcap i.1,sq_nonneg (n:ℝ)]
    let f := fun u v => if u ≠ v then Y (some u) (some v) else 0
    have hf (u v) : 0 ≤ f u v := by unfold f; split; exact hn _ _; exact le_rfl
    have hi : f i j ≤ ∑ u, ∑ v, f u v :=
      (single_le_sum (fun v _ => hf i v) (mem_univ j)).trans
        (single_le_sum (fun u _ => sum_nonneg fun v _ => hf u v) (mem_univ i))
    have he := hi.trans hoff
    rw [show f i j = _ from if_pos h] at he
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : (Fintype.card (Lit n q) : ℝ) = (n:ℝ)*q := by simp [Lit]
  conv_rhs => rw [← hc]
  unfold potential
  apply sum_bound
  intro i j
  rw [hx,sub_zero]
  exact pow_le_pow_left₀ (hn i j) (hb i j) _
end Descent
open Descent
open Classical in
theorem solution (q : ℕ) (hq : 1 ≤ q) :
    ∃ alg : RecoveryInput q → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput id alg) ∧
      (∀ x, (alg x).length = x.n) ∧
      (∀ x, x.k = 1 → outputSet x.n (alg x) = ∅) ∧
      ∀ x : RecoveryInput q, 2 ≤ x.k → x.k ≤ x.n →
        let G := incompatibility x.labels
        let B := (x.budget : ℝ) + 1
        let R := 5 + 2 * ((x.n : ℝ) * q)^2 + 2 * q
        let ε := (2 * ((x.n : ℝ) + 1) * R)⁻¹
        ∃ X : Gram (Fin x.n × Fin q),
          (X + ε • (1 : Gram (Fin x.n × Fin q))).PosSemidef ∧
          X none none = 1 ∧
          (∀ v, X none (some v) = X (some v) (some v)) ∧
          (∀ v w, -ε ≤ X (some v) (some w)) ∧
          (∑ v, ∑ w, if v ≠ w then X (some v) (some w) else 0) ≤
            (x.k : ℝ) * (x.k - 1 : ℝ) + ε ∧
          (∑ v, ∑ w, if G.Adj v w then X (some v) (some w) else 0) / 2 ≤ B + ε ∧
          (∀ i, variableMass X i ≤ 1 + ε) ∧
          (∀ Y, liftedFeasible G x.k B Y → mass Y ≤ mass X + 1/2) ∧
          (∀ i, i ∈ outputSet x.n (alg x) ↔
            1 + R * ε ≤ 2 * (variableMass X i + q * (2 * ε))) := by
  obtain ⟨alg,ht,hl,h1,hrun⟩ := lifted_update_trace q hq
  refine ⟨alg,ht,hl,h1,?_⟩
  intro x hk hn
  let I := Lit x.n q
  let G := incompatibility x.labels
  let B := (x.budget : ℝ) + 1
  let d := x.n*q
  let R := 5 + 2 * ((x.n : ℝ) * q)^2 + 2 * q
  let ε := (2 * ((x.n : ℝ) + 1) * R)⁻¹
  let H := 16 * (d+1)^2
  let L := 4 * (x.n+1) * (5 + 2*d^2 + 2*q)
  let N := (d^2 * (x.n^2+1)^2 + 1) * H * L^2
  obtain ⟨X,b,_,hx,ha,hp,hlow,ho,he,hv,hbits,hstep⟩ := hrun x hk hn
  refine ⟨X b,hp,(ha b).2.1,(ha b).2.2,hlow,ho,he,hv,?_,hbits⟩
  intro Y hy
  by_contra! hgap
  have hinit := initial_bound hn (X 0) Y hx hy
  obtain ⟨⟨hpsd,h00,hdiag,hpos,hoff,hedge⟩,hcap⟩ := hy
  have hsym : Y.IsSymm := by
    ext i j
    simpa using hpsd.1.apply i j
  have hH : 0 < (H:ℝ) := by unfold H; positivity
  have hL : 0 < (L:ℝ) := by unfold L; positivity
  have hc : (Fintype.card I : ℝ)^2 * 16 ≤ H := by
    have hcard : Fintype.card I = d := by simp [I,Lit,d]
    rw [hcard]
    unfold H
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hε : (L:ℝ)⁻¹ = ε/2 := by
    unfold L ε R d
    push_cast
    rw [← inv_mul_eq_div,← _root_.mul_inv_rev]
    congr 1
    ring
  have hhalf : (L:ℝ)⁻¹ ≤ 1/2 := by
    have h : 2 ≤ (L:ℝ) := by
      unfold L
      push_cast
      have h2 : 1 ≤ (x.n:ℝ)+1 := by simp
      have h3 : 1 ≤ 5 + 2*(d:ℝ)^2 + 2*q := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
      nlinarith [one_le_mul_of_one_le_of_one_le h2 h3]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  have hdec (t : ℕ) (ht : t < N) :
      potential (X (t+1)) Y + ((H:ℝ) * (L:ℝ)^2)⁻¹ ≤ potential (X t) Y := by
    obtain ⟨D,hd,hupdate,hcases⟩ := hstep t ht
    apply progress _ _ _ D _ _ hH hL hc hd hupdate
    have cut_ok (f : Gram I → ℝ)
        (h : f (X t) ≤ -ε/2 ∧ ∀ Z : Gram I,
          (Z.IsSymm ∧ Z none none = 1 ∧ ∀ i, Z none (some i) = Z (some i) (some i)) →
          f Z - f (X t) = gain (X t) Z D) (hf : 0 ≤ f Y) :
        (L:ℝ)⁻¹ ≤ gain (X t) Y D := by
      rw [← h.2 Y ⟨hsym,h00,hdiag⟩,hε]
      linarith [h.1]
    rcases hcases with ⟨hm,hs⟩|⟨i,j,h⟩|h|h|⟨i,h⟩|⟨z,h⟩
    · have heq : mass Y - mass (X t) = gain (X t) Y D := hs Y ⟨hsym,h00,hdiag⟩
      rw [← heq]
      linarith only [hgap,hm,hhalf]
    · exact cut_ok (fun Z => Z (some i) (some j)) h (hpos i j)
    · exact cut_ok (fun Z => (x.k:ℝ) * (x.k - 1 : ℝ) -
        ∑ i, ∑ j, if i ≠ j then Z (some i) (some j) else 0) h (sub_nonneg.mpr hoff)
    · exact cut_ok (fun Z => B - (∑ i, ∑ j, if G.Adj i j then Z (some i) (some j) else 0) / 2)
        h (sub_nonneg.mpr hedge)
    · exact cut_ok (fun Z => 1 - variableMass Z i) h (sub_nonneg.mpr (hcap i))
    · apply cut_ok (fun Z => z ⬝ᵥ (Z *ᵥ z)) h
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z
  have hcumul := telescope X Y _ hdec
  have heq : (N:ℝ) * ((H:ℝ) * (L:ℝ)^2)⁻¹ =
      ((x.n:ℝ)*q)^2 * ((x.n:ℝ)^2+1)^2 + 1 := by
    unfold N
    push_cast
    rw [show (d:ℝ) = (x.n:ℝ)*q by simp [d]]
    field_simp
  rw [heq] at hcumul
  linarith only [hcumul,hinit]
end
