-- Prove2me | solution 1 for Delayed.delayedViolations
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-13T03:15:07.815616+00:00
-- url     : https://prove2.me/submissions/6bebceec-e311-4bd1-a98d-2656055dfc75

import Definitions.hex_12.hex_9e.Def_DelayedChannelData
import Mathlib.Computability.Partrec
import Definitions.hex_0b.hex_a2.Def_DVPairs
import Definitions.hex_7b.hex_79.Def_DVSearch
import Definitions.hex_e7.hex_d7.Def_DVUniform

section

/- Delayed.Proof.MaskParameters -/
/-!
# Integer parameters for the split mask

Use the square-root interval from the contact parameters. At one site
the total number of visible sublabels is at most the field size squared.
-/

namespace Delayed.Proof

open Nonadditivity

theorem exists_mask_prime :
    ∃ p : ℕ, p.Prime ∧ 40000 ≤ p ∧ 336 ≤ Real.log (p:ℝ) ∧
      Nonempty (QualitativeParameters.Bounds p) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp 336)
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (max 40000 n)
  have big : 336 ≤ Real.log (p:ℝ) := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)).mpr
    (hn.trans (Nat.cast_le.mpr ((le_max_right _ _).trans h)))
  exact ⟨p, hp, (le_max_left _ _).trans h, big, QualitativeParameters.wide_bounds p big⟩

variable {p : ℕ} [Fact p.Prime]

/-- The explicit split counts realize the required retention probability. -/
theorem mask_parameters (Q : QualitativeParameters.Bounds p) :
    let q := Nat.sqrt p
    let a := p - q
    let b := q*(q-1)
    0 < a ∧ 0 < q ∧ q ≤ p ∧ Q.l = (a:ℝ)/(a+(b:ℝ)) ∧ (q:ℝ) = Q.root ∧ a*p + b*q ≤ p^2 := by
  intro q a b
  have hq : 0 < q := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have hlt : q < p := Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt
  refine ⟨Nat.sub_pos_of_lt hlt, hq, hlt.le, ?_, Q.root_eq.symm, ?_⟩
  · change Q.l = ((p-q:ℕ):ℝ) / (((p-q:ℕ):ℝ) + ((q*(q-1):ℕ):ℝ))
    rw [Q.l_eq, ← show (q:ℝ) = Q.root from Q.root_eq.symm, Nat.cast_sub hlt.le,
      Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
    congr 1
    ring
  · have hb : b ≤ p := (Nat.mul_le_mul_left q (Nat.sub_le q 1)).trans (Nat.sqrt_le p)
    calc
      _ ≤ a*p + p*q := Nat.add_le_add_left (Nat.mul_le_mul_right q hb) _
      _ = (a+q)*p := by rw [add_mul, mul_comm q]
      _ = p^2 := by rw [show a+q = p from Nat.sub_add_cancel hlt.le, sq]

theorem exists_mask_parameters (Q : QualitativeParameters.Bounds p) (hp : 40000 ≤ p) :
    ∃ a b q : ℕ, 0 < a ∧ 0 < q ∧ q ≤ p ∧ Q.l = (a:ℝ)/(a+(b:ℝ)) ∧
      (q:ℝ) = Q.root ∧ a*p + b*q ≤ p^3 ∧ p*(a*p + b*q) ≤ p^4 := by
  obtain ⟨ha, hq, hqp, hl, hr, hs⟩ := mask_parameters Q
  have ht := hs.trans (Nat.pow_le_pow_right (show 0 < p by omega) (by decide : 2 ≤ 3))
  exact ⟨_, _, _, ha, hq, hqp, hl, hr, ht, (Nat.mul_le_mul_left p ht).trans_eq (pow_succ' p 3).symm⟩

end Delayed.Proof

end

section

/- Delayed.Proof.UniformPair -/
/-!
# Existence of finite rational witnesses at a common order

The prime, integer root and size constant are chosen before the request.
A single alternating form works for all words at the chosen width.
The correlated Fourier mixture supplies a rational witness for the
rank test. Every nontrivial short test holds strictly.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.CoreTensor Nonadditivity.Channels Nonadditivity.Entropy
open scoped NNReal
namespace Delayed.Proof

def HasTestPair (s K N g Δ : ℕ) : Prop :=
  ∃ d t a b : ℕ, (5*d+4)*Δ ≤ K*g*(N+Δ)^2 ∧
    ∃ k l o u v w : ℕ, 0 < k ∧ 0 < l ∧
      ∃ P : KrausChannel (Fin k) (Fin o) (Fin v),
      ∃ Q : KrausChannel (Fin l) (Fin u) (Fin w),
        PairTests P Q (1+(s:ℝ≥0)⁻¹) N g (N+Δ-1) d t a b

theorem uniform_pair :
    ∃ s K : ℕ, 0 < s ∧ ∀ N g Δ : ℕ, 0 < N → 0 < g → 0 < Δ → HasTestPair s K N g Δ := by
  obtain ⟨p, hprime, hp, big, ⟨M⟩⟩ := exists_mask_prime
  letI : Fact p.Prime := ⟨hprime⟩
  obtain ⟨s, ξ, hs, hξ, hξ', hβ, h₂, hb, hcost⟩ := test_order p hp
  let β := 1+(s:ℝ≥0)⁻¹
  obtain ⟨a,b,q,ha,hq,hqp,hl,hr,hn,_⟩ := exists_mask_parameters M hp
  let e := 10000 * (Nat.clog 2 p)^2
  let A := Scalar.log2 (1+M.k*M.u^2)/2
  let k := 2 * (p ^ 16 + 16 * p * (1 + e) + 1)
  obtain ⟨c, hc⟩ := exists_nat_ge (Scalar.log2 (Fintype.card (ZMod p)ˣ))
  obtain ⟨C, cost⟩ := mask_size p a b q (maskTarget p a b q A) (partnerTarget p A)
  refine ⟨s, (25*(C+1)+54)*k*(c+2), hs, ?_⟩
  intro N g Δ hN hg hΔ
  let m := 2 * (p ^ 16 + (16 * p * (g+c+1 + e) * (N + Δ)) / Δ + 1)
  obtain ⟨hm, size, hw, hk⟩ := width_bounds p e N (g+c+1) Δ hprime.pos hN (by omega) hΔ
  have pos : 0 < m := (pow_pos hprime.pos 16).trans_le size
  have he : e ≤ m / p := moment_error_bound p m hp size
  obtain ⟨hd, ho, hv, hU, hV⟩ := cost m pos (Fin (p ^ (m / 2))) (Fintype.card_fin _)
  let U := m * maskTarget p a b q A
  let V := m * partnerTarget p A
  have two := Nonadditivity.DeterministicCatalogue.odd_characteristic big
  obtain ⟨J, alt, nd, pass⟩ := uniform_forms big hp hm size M
  obtain ⟨X, _, _, P, Q, hP, hQ, hS, hT, ⟨ρ, hρ, hrank⟩, _⟩ :=
    weyl_pair a b q ha hq A (ChartCore.matrix J).toBilin' alt nd two
  have hdim : Fintype.card (ZMod p × Fin (p^(m/2))) ≤ 2^(C*m) := by
    simpa only [Fintype.card_prod, ZMod.card] using! hd
  have H := pair_buffer P Q C k N g Δ m p e c U V β hN hg hΔ hprime.pos h₂ hw hk
    hdim hdim ho hv hU hV hP hQ
  suffices H' : ∃ d t i j : ℕ, (5*d+4)*Δ ≤ ((25*(C+1)+54)*k*(c+2))*g*(N+Δ)^2 ∧
      PairTests P Q β N g (N+Δ-1) d t i j by
    obtain ⟨d,t,i,j,hsize,ht⟩ := H'
    exact ⟨d,t,i,j,hsize,pairTests_fin P Q ht⟩
  apply H
  · intro n hn'
    apply (hS n β _).mpr
    intro z σ
    let F := scaledPhase (ChartCore.matrix J).toBilin' alt nd X
    obtain ⟨τ,f,test⟩ := word_strip_test a b q ha hq (mask_kraus_size p a b q hp hn)
      F (scaledPhase_projective _ alt nd X) z hξ hξ' hb σ
    have h := scaled_mask_rate a b q ha hq M hl hr big hm size he J alt nd pass X n hn' z τ
    refine le_trans ?_ (strip_transfer (n := n) (m := m) hξ hξ' (by positivity)
      hβ hb hcost f test h)
    change (n:ℝ)*(U + (m:ℝ)/(2*p)) ≤ n * (U + (m:ℝ)/p) - (n:ℝ)*m/(2*p)
    exact le_of_eq (by ring)
  · intro i j _
    exact (hT i j 2 _).mpr (scaled_mixed_rate a b q ha hq hqp M hl hr two hm J alt nd
      (e := e) (fun r => (pass r).2.2) X i j)
  · exact ⟨ρ,hρ,hrank.trans (add_le_add_right hc _)⟩

end Delayed.Proof

end

section

/- Delayed.Proof.PairSearch -/
/-!
# A total algorithm for the two rational branches

Search jointly for the output code and the auxiliary certificates.
On requests containing a zero, replace each zero by one. This makes
the algorithm total without imposing a conclusion on these requests.
-/

set_option autoImplicit false
open Noncomputability
namespace Delayed.Proof

theorem hasTestPair_code {s K N g Δ : ℕ} (hs : 0 < s) (h : HasTestPair s K N g Δ) :
    ∃ z w, PairCheck s K N g Δ z w := by
  obtain ⟨d,t,a,b,size,k,l,o,u,v,r,hk,hl,P,Q,H⟩ := h
  obtain ⟨c,hc⟩ := (exists_table_iff P).mpr H.first
  obtain ⟨c',hc'⟩ := (exists_table_iff Q).mpr H.second
  refine ⟨(((d,t),a,b),((k,o),c),((l,u),c')), (pairCheck_iff hs K N g Δ _).mpr ?_⟩
  exact ⟨size,hk,hl,v,r,P,Q,hc,hc',H⟩

theorem pair_search {s K : ℕ} (hs : 0 < s)
    (hall : ∀ N g Δ : ℕ, 0 < N → 0 < g → 0 < Δ → HasTestPair s K N g Δ) :
    ∃ alg : DelayRequest → PairCode, Computable alg ∧
      ∀ N g Δ : ℕ, 0 < N → 0 < g → 0 < Δ → RealizesPair s K N g Δ (alg (N,g,Δ)) := by
  -- Assemble the standard product encodings one layer at a time.
  letI : Primcodable GramWitness := inferInstance
  letI : Primcodable LongWitness := inferInstance
  letI : Primcodable PairWitness := inferInstance
  letI : Primcodable (PairCode × PairWitness) := Primcodable.prod
  let R (x : DelayRequest) (v : PairCode × PairWitness) :=
    PairCheck s K (x.1+1) (x.2.1+1) (x.2.2+1) v.1 v.2
  have test : PrimrecPred fun z : DelayRequest × (PairCode × PairWitness) => R z.1 z.2 := by
    open Primrec in
      exact pairCheck_rec (const s) (const K) (succ.comp (fst.comp fst))
        (succ.comp (fst.comp (snd.comp fst))) (succ.comp (snd.comp (snd.comp fst)))
        (fst.comp snd) (snd.comp snd)
  have total (x : DelayRequest) : ∃ v, R x v := by
    obtain ⟨z,w,h⟩ := hasTestPair_code hs
      (hall (x.1+1) (x.2.1+1) (x.2.2+1) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _))
    exact ⟨(z,w),h⟩
  obtain ⟨f,hf,h⟩ := computable_witness R test.computablePred total
  let pred (x : DelayRequest) : DelayRequest := (x.1-1,x.2.1-1,x.2.2-1)
  have hp : Primrec pred := by
    open Primrec in
      exact (nat_sub.comp fst (const 1)).pair ((nat_sub.comp (fst.comp snd) (const 1)).pair
        (nat_sub.comp (snd.comp snd) (const 1)))
  refine ⟨fun x => (f (pred x)).1, Computable.fst.comp (hf.comp hp.to_comp), ?_⟩
  intro N g Δ hN hg hΔ
  have ht := h (pred (N,g,Δ))
  simp only [R, pred, Nat.sub_add_cancel hN, Nat.sub_add_cancel hg, Nat.sub_add_cancel hΔ] at ht
  exact (pairCheck_iff hs K N g Δ _).mp ⟨_,ht⟩

theorem computable_pair :
    ∃ (s K : ℕ) (alg : DelayRequest → PairCode), 0 < s ∧ Computable alg ∧
      ∀ N g Δ : ℕ, 0 < N → 0 < g → 0 < Δ → RealizesPair s K N g Δ (alg (N,g,Δ)) := by
  obtain ⟨s,K,hs,h⟩ := uniform_pair
  obtain ⟨alg,ha,he⟩ := pair_search hs h
  exact ⟨s,K,alg,hs,ha,he⟩

end Delayed.Proof

end

/- Delayed.Proof.Construction -/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal
open Delayed
open Delayed.Proof

theorem solution :
    ∃ (δ : ℝ) (K : ℕ)
      (header : ℕ × ℕ × ℕ → ℕ × (ℕ × ℕ) × (ℕ × ℕ))
      (entry : (ℕ × ℕ × ℕ) × Bool × (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)),
      0 < δ ∧ Computable header ∧ Computable entry ∧
      ∀ N g Δ : ℕ, 0 < N → 0 < g → 0 < Δ →
        let s := (N, g, Δ)
        let h := header s
        let q := h.1
        let R : ℤ := (h.2.1.1 : ℤ) - h.2.1.2
        let t : ℤ := (h.2.2.1 : ℤ) - h.2.2.2
        q * Δ ≤ K * g * (N + Δ) ^ 2 ∧
        ∃ (f f₀ : ℕ) (T : KrausChannel (Fin (2 ^ q)) (Fin (2 ^ q)) (Fin f))
          (T₀ : KrausChannel (Fin (2 ^ q)) (Fin (2 ^ q)) (Fin f₀)),
          encodesChoi T (fun ijab => entry (s, false, ijab)) ∧
          encodesChoi T₀ (fun ijab => entry (s, true, ijab)) ∧
          mixedUnitary T ∧ mixedUnitary T₀ ∧
          (∀ ρ, T.output (T.output ρ) = maximallyMixed _) ∧
          (∀ ρ, T₀.output (T₀.output ρ) = maximallyMixed _) ∧
          (∀ j : ℕ, normalizedPowerHolevo T₀ j = (R : ℝ)) ∧
          (∀ j : ℕ, j + 1 ≤ N →
            normalizedPowerHolevo T j = (R : ℝ) ∧
            ∀ α : ℝ≥0, (α : ℝ) ≤ 1 + δ →
              IsLeast (renyiBits α '' (positiveTensorPower T j).outputs)
                (((j + 1 : ℕ) : ℝ) * (t : ℝ))) ∧
          (∀ j : ℕ, N + Δ ≤ j + 1 →
            (R : ℝ) + g < normalizedPowerHolevo T j ∧
            ∀ α : ℝ≥0, (α : ℝ) ≤ 1 + δ →
              ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) <
                ((j + 1 : ℕ) : ℝ) * ((t : ℝ) - g)) := by
  obtain ⟨s,K,alg,hs,ha,valid⟩ := computable_pair
  refine ⟨(s:ℝ)⁻¹,K,fun r => pairHeader (alg r),delayEntry alg,by positivity,
    pairHeader_rec.to_comp.comp ha,delayEntry_comp ha,?_⟩
  intro N g Δ hN hg hΔ
  exact final_rates hN hg hΔ (valid N g Δ hN hg hΔ)
