-- Prove2me | solution 1 for BipartiteMatchingHT.Delay.lemma_3
-- status  : ACCEPTED   (disprove)
-- author  : @sockpaprika
-- created : 2026-12-01T15:02:38.681404+00:00
-- url     : https://prove2.me/submissions/3bc11e0e-4fb8-41cd-97b7-2ea7cdf5e51e

import Definitions.hex_aa.hex_0f.Def_BipartiteMatchingHT_Delay_Queue
import Definitions.hex_6d.hex_bf.Def_BipartiteMatchingHT_Delay_Components

open BipartiteMatchingHT.Delay Finset
open scoped BigOperators ENNReal

namespace EmptyCut
private def M : Model 1 1 where
  classes_pos := by decide
  servers_pos := by decide
  compatible := fun _ _ => true
  nominal := fun _ => 1
  service := fun _ => 1
  nominal_pos := by simp
  service_pos := by simp
  balance := rfl

private def busy : Job 1 1 := ⟨0,some 0,false⟩
private def waitJob : Job 1 1 := ⟨0,none,false⟩
private def st : ℕ → QueueState 1 1
  | 0 => ⟨[],[0]⟩
  | k+1 => ⟨busy :: List.replicate k waitJob, []⟩

private theorem arr (k : ℕ) : arrival M (st k) 0 = st (k+1) := by
  cases k with
  | zero => rfl
  | succ k => simp [arrival,st,List.replicate_succ',waitJob]
private theorem dep (k : ℕ) : completion M (st k) 0 = st (k-1) := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => simp [completion,st,busy,waitJob,allocate,M,List.replicate_succ, List.filter_replicate]
private theorem reach (k : ℕ) : Reachable M (st k) := by
  induction k with
  | zero => exact ⟨Equiv.refl _,[], rfl⟩
  | succ k ih => obtain ⟨s,es,he⟩ := ih; exact ⟨s, es ++ [.inl 0], by simp [he, queueStep, arr]⟩

/-- Pair each transition from k to k+1 with the reverse one. The term for the
null completion at zero is precisely the boundary term in the second series. -/
private theorem reflect (H g : ℕ → ℝ≥0∞) (a b : ℝ≥0∞) (hab : a+b=1)
    (bal : ∀ k, H k*a = H (k+1)*b) :
    ∑' k, H k * (a*g (k+1) + b*g (k-1)) = ∑' k, H k*g k := by
  let F k := H k*b*g k
  let G k := H k*a*g k
  have h1 : (∑' k, H k*a*g (k+1)) = ∑' k, F (k+1) := by simp only [bal, F]
  have h2 : (∑' k, H k*b*g (k-1)) = F 0 + ∑' k, G k := by
    rw [tsum_eq_zero_add' ENNReal.summable]; congr 1
    apply tsum_congr; intro k; simp [G,bal k]
  have h3 : (∑' k, F k) = F 0 + ∑' k, F (k+1) := tsum_eq_zero_add' ENNReal.summable
  simp only [mul_add, ← mul_assoc, ENNReal.tsum_add, h1, h2]
  rw [← add_assoc, add_comm _ (F 0), ← h3, ← ENNReal.tsum_add]
  apply tsum_congr; intro k; simp [F,G,← add_mul,← mul_add,add_comm b a,hab]

private noncomputable def H (ρ : ℝ) (k : ℕ) := ENNReal.ofReal ((1-ρ)*ρ^k)
private theorem normH {ρ : ℝ} (hr : 0 < ρ) (hl : ρ < 1) : ∑' k, H ρ k = 1 := by
  have hs := (hasSum_geometric_of_lt_one hr.le hl).mul_left (1-ρ)
  unfold H; rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by linarith) (pow_nonneg hr.le k)) hs.summable, hs.tsum_eq]; simp [ne_of_gt (sub_pos.mpr hl)]

private theorem admiss : Admissible M := by
  refine ⟨0,le_rfl,zero_lt_one,?_⟩
  intro ρ hr hl
  classical
  let C := queueChain M ρ hr.le
  let a := C.weight (.inl 0)
  let b := C.weight (.inr 0)
  have tot : C.total = ρ+1 := by simp [C,EventChain.total,queueChain,Fintype.sum_sum_type,M]
  have ha : a = ENNReal.ofReal (ρ/(ρ+1)) := by simp only [a,EventChain.weight,tot]; simp [C,queueChain,M]
  have hb : b = ENNReal.ofReal (1/(ρ+1)) := by simp only [b,EventChain.weight,tot]; simp [C,queueChain,M]
  have den : 0 < ρ+1 := by linarith
  have hab : a+b = 1 := by rw [ha,hb,← ENNReal.ofReal_add (div_nonneg hr.le den.le) (by positivity),← add_div,div_self den.ne']; simp
  have bal (k) : H ρ k*a = H ρ (k+1)*b := by
    rw [ha,hb,H,H,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  let p (q : QueueState 1 1) := ∑' k, if st k = q then H ρ k else 0
  have push (g : QueueState 1 1 → ℝ≥0∞) : ∑' q, p q * g q = ∑' k, H ρ k * g (st k) := by
    simp only [p, ← ENNReal.tsum_mul_right]; rw [ENNReal.tsum_comm]; apply tsum_congr; intro k
    simp [ite_mul]
  refine ⟨p,hr.le,⟨?_,?_⟩,?_⟩
  · simpa [normH hr hl] using push (fun _ => 1)
  · intro y; rw [push]
    let g (k : ℕ) : ℝ≥0∞ := if st k = y then 1 else 0
    have kern (k) : C.kernel (st k) y = a*g (k+1) + b*g (k-1) := by
      simp [EventChain.kernel,Fintype.sum_sum_type,g,a,b,C,queueChain,queueStep,arr,dep,mul_ite]
    change (∑' k, H ρ k * C.kernel (st k) y) = p y
    rw [show (∑' k, H ρ k * C.kernel (st k) y) = ∑' k, H ρ k*g k by simpa only [kern] using reflect (H ρ) g a b hab bal]; simp [g,p,mul_ite]
  · intro q hq; have hn (k) : st k ≠ q := fun e => hq (e ▸ reach k)
    simp [p,hn]

end EmptyCut

open EmptyCut in
theorem solution : ¬ (∀ {n m : ℕ} (D : BipartiteMatchingHT.Delay.Model n m)
    (hD : BipartiteMatchingHT.Delay.Admissible D),
    (∀ k : BipartiteMatchingHT.Delay.Component D,
      D.demand (BipartiteMatchingHT.Delay.componentClasses D k) =
        D.capacity (BipartiteMatchingHT.Delay.componentServers D k)) ∧
    (∀ k : BipartiteMatchingHT.Delay.Component D, ∀ A : Finset (Fin m),
      A ⊂ BipartiteMatchingHT.Delay.componentServers D k →
      BipartiteMatchingHT.Delay.onlyClasses D.residual A ⊂
        BipartiteMatchingHT.Delay.componentClasses D k ∧
      D.demand (BipartiteMatchingHT.Delay.onlyClasses D.residual A) < D.capacity A ∧
      BipartiteMatchingHT.Delay.onlyClasses D.edge A ⊆
        BipartiteMatchingHT.Delay.onlyClasses D.residual A ∧
      D.demand (BipartiteMatchingHT.Delay.onlyClasses D.edge A) < D.capacity A) ∧
    (∀ σ ∈ BipartiteMatchingHT.Delay.orders D, ∀ r : ℕ,
      1 ≤ r → r ≤ BipartiteMatchingHT.Delay.componentCount D →
      BipartiteMatchingHT.Delay.onlyClasses D.residual
        (BipartiteMatchingHT.Delay.prefixServers D σ r) =
          BipartiteMatchingHT.Delay.prefixClasses D σ r ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        D.slack ρ (BipartiteMatchingHT.Delay.prefixServers D σ r) =
          (1 - ρ) * D.capacity (BipartiteMatchingHT.Delay.prefixServers D σ r))) := by
  intro claim
  let k := serverComponent M 0
  have hs : ∅ ⊂ componentServers M k := by
    apply Finset.empty_ssubset.mpr
    exact ⟨0, by classical simp [componentServers,k]⟩
  have h := ((claim M admiss).2.1 k ∅ hs).2.1
  have nn : 0 ≤ M.demand (onlyClasses M.residual ∅) := sum_nonneg (fun i _ => (M.nominal_pos i).le)
  simpa [Model.capacity] using (lt_of_le_of_lt nn h)

