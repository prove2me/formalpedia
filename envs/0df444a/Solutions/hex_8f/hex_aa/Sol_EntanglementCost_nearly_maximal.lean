-- Prove2me | solution 1 for EntanglementCost.nearly_maximal
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-12T21:27:28.240808+00:00
-- url     : https://prove2.me/submissions/81aad597-f78e-4e2f-a518-cdcbbb345229

import Definitions.hex_95.hex_1e.Def_ECRetention

-- EntanglementCost.Binary.Retained
/-!
# Entropy retained by the first channel

For a pure input, each retained entropy equals the entropy of the
corresponding subspace. Concavity then extends the bound to every
joint input, with no independence assumption on the sites.
-/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset
open scoped Classical BigOperators
variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {b n : ℕ} {e : Even b} {M N : Auto (Space b)} {h : Fin 6 → Auto (Space b)}
  {P : Paulis (binaryForm e M N h) d} (A : Factors P)

theorem pure_retained (rank : rankCondition M N) {ρ : DensityMatrix (Fin n → d)} (pure : IsPure ρ) :
    (n:ℝ) * ((b:ℝ)/1656 * Real.log 2) ≤ retainedEntropy A ρ := by
  have lower := mean_entropy (P.word (Fin n)) rank pure
  rw [Fintype.card_fin] at lower
  let f (s : Fin n → Block) := ((chosen A s).output ρ).vonNeumann
  have each (v : Finset (Fin n)) (c : Fin n → Fin 2) (s : Fin n → Fin 6) :
      (P.word (Fin n)).entropy ρ (graphs b v s ⊔ controls b vᶜ c) =
        f (branchWord v c s) / Real.log 2 := by
    rw [branch_space]
    exact word_entropy A _ e (binary_alt e M N h) (binary_nd e M N h) (binary_block e M N h) pure
  simp only [each,← expect_div] at lower
  rw [branch_law,le_div_iff₀ Scalar.log_two_pos,mul_assoc] at lower
  exact lower

theorem retained_all_inputs (rank : rankCondition M N) (ρ : DensityMatrix (Fin n → d)) :
    (n:ℝ) * ((b:ℝ)/1656 * Real.log 2) ≤ retainedEntropy A ρ := by
  have lower := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (pure_retained A rank (ρ:=eigenstate ρ i) ⟨_,rfl⟩)
      (ρ.weights_nonneg i)
  rw [← sum_mul,ρ.weights_sum,one_mul] at lower
  unfold retainedEntropy at *
  simp only [mul_sum] at lower
  rw [sum_comm] at lower
  refine lower.trans (sum_le_sum fun s _ => ?_)
  have k := EntropyMixtures.densityMatrix_mixture_entropy_concave ρ.weights ρ.weights_nonneg
    ρ.weights_sum (fun i => (chosen A s).output (eigenstate ρ i))
  rw [mixture_output,spectral_mixture] at k
  have pos : 0 ≤ chance s := prod_nonneg fun _ _ => (law_pos _).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k pos)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem retained_bound (b : ℕ) (even : Even b) : RetainedBound b even := by
  intro M N rank h R P A n ρ
  exact retained_all_inputs A rank ρ

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.SelectionRate
/-! How a uniform lower bound on the retained entropy controls capacity. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels RegularizedHolevo ActualConsequences Finset
open scoped Classical Matrix
variable {b n : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {B : LinearMap.BilinForm K (Labels b)} {P : Paulis B d} (A : Factors P)

theorem mean_site (f : Block → ℝ) (j : Fin n) :
    ∑ s : Fin n → Block, chance s * f (s j) = ∑ i, law i * f i := by
  let g (k : Fin n) (i : Block) := law i * (if k = j then f i else 1)
  have total (k : Fin n) : ∑ i, g k i = if k = j then ∑ i, law i * f i else 1 := by
    by_cases h : k = j <;> simp only [g,h,if_true,if_false,mul_one,law_total]
  calc
    _ = ∑ s : Fin n → Block, ∏ i, g i (s i) := by
      refine sum_congr rfl fun s _ => ?_
      simp only [g,prod_mul_distrib,chance]
      rw [prod_ite_eq' univ j (fun k => f (s k)),if_pos (mem_univ _)]
    _ = _ := by rw [← Fintype.prod_sum]; simp [total]

theorem mean_size (even : Even b) (n : ℕ) :
    ∑ s : Fin n → Block, chance s * Real.log (Fintype.card (KeptWord b s)) =
      n * (3*(b:ℝ)/4 * Real.log 2) := by
  let f (i : Block) := Real.log (Fintype.card (Kept b i))
  have eq (s : Fin n → Block) : Real.log (Fintype.card (KeptWord b s)) = ∑ i, f (s i) := by
    rw [Fintype.card_pi,Nat.cast_prod,Real.log_prod (fun i _ => by positivity)]
  simp only [eq,mul_sum]
  rw [sum_comm]
  have each (j : Fin n) : ∑ s : Fin n → Block, chance s * f (s j) = 3*(b:ℝ)/4 * Real.log 2 :=
    (mean_site f j).trans (mean_log_size even)
  rw [sum_congr rfl (fun j _ => each j),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

omit [Nonempty d] in
theorem retained_upper (even : Even b) (ρ : DensityMatrix (Fin n → d)) :
    retainedEntropy A ρ ≤ n * (3*(b:ℝ)/4 * Real.log 2) := by
  rw [← mean_size even]
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => (law_pos _).le)
  exact DensityMatrix.vonNeumann_le_log_dim _

theorem selection_rate (even : Even b) (r : ℝ)
    (lower : ∀ (n : ℕ) (ρ : DensityMatrix (Fin (n+1) → d)),
      ((n+1:ℕ):ℝ) * (r * Real.log 2) ≤ retainedEntropy A ρ) :
    (FiniteQuantumChannel.ofKraus (selection A)).regularizedHolevo ≤ 3*b/4 - r := by
  apply (mul_le_mul_iff_left₀ Scalar.log_two_pos).mp
  apply Dilation.cap_of_block_bounds
  intro n
  change (positiveTensorPower (selection A) n).holevo / Real.log 2 / (n+1:ℕ) * Real.log 2 ≤ _
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ Scalar.log_two_pos.ne']
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← KrausChannel.holevo_reindex _ (TensorFlags.tuple d n) (gather (Kept b) n)]
  have he : (grouped A n).holevo = _ := KrausChannel.holevo_eq_of_map_eq _ _
    (KrausChannel.reindexKraus_map
      ((positiveTensorPower (selection A) n).reindex (TensorFlags.tuple d n)
        (gather (Kept b) n)) (gather (Rest b) n))
  rw [← he]
  refine (FlagEntropy.range_holevo _ (shannon (chance (n:=n+1)) + ↑(n+1:ℕ)*(r*Real.log 2))
    (shannon (chance (n:=n+1)) + ↑(n+1:ℕ)*(3*(b:ℝ)/4*Real.log 2)) ?_).trans_eq (by ring)
  intro ρ
  rw [parallel_entropy]
  exact ⟨add_le_add_right (lower n ρ) _,add_le_add_right (retained_upper A even ρ) _⟩

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Realization
/-! Both concrete channels on the three axes with a single choice of the parity maps. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Channels Entropy
open scoped Classical Matrix
variable {b : ℕ}

theorem realization (hb : 6 ≤ b) (even : Even b) :
    ∃ (M N : Auto (Space b)) (h : Fin 6 → Auto (Space b)) (R : Submodule K (Labels b))
      (P : Paulis (binaryForm even M N h) R)
      (U : Seeds b → Seeds b → unitary (Matrix R R ℂ)) (A : Factors P),
    rankCondition M N ∧ Companion P U ∧ LocalBranches P (selection A) ∧
    Fintype.card (Output b) ≤ 2^(b+2) ∧ Fintype.card (Lost b) ≤ 2^(9*b/2+3) ∧
    ((selection A).output (maximallyMixed R)).vonNeumann =
      shannon law + 3*(b:ℝ)/4 * Real.log 2 ∧ BasisBound A U := by
  obtain ⟨M,N,hm⟩ := pairing hb (dot b) (dot_nd b) (dot_refl b)
  obtain ⟨h,R,P,U,A,hq,hl,ho,he,hv⟩ := selected_pair hb even
    (fun _ => controlForm b) (targetForm b even) (parities M N)
    (fun _ => symplectic_nd _) (fun _ => symplectic_alt _) (symplectic_nd _)
    (symplectic_alt _) (parities_iso M N)
  exact ⟨M,N,h,R,P,U,A,hm,hq,hl,ho,he,selection_mixed A even,hv⟩

end EntanglementCost.Binary

end

-- EntanglementCost.Binary
/-! Passing from the channel bounds to the two sequences of states. -/
noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy ActualConsequences Filter Topology
open scoped Classical

/-- Sufficient conditions from Lemma 5. The quantified input basis must
be the same for every component of the joint ensemble. -/
theorem nearly_maximal_of_channels
    (channels : ∀ b : ℕ, 6 ≤ b → Even b → ∃ P Q : FiniteQuantumChannel,
      Fintype.card P.Input = 2 ^ (5 * b) ∧ Fintype.card Q.Input = 2 ^ (5 * b) ∧
      Fintype.card P.Output ≤ 2 ^ (b+2) ∧ Fintype.card Q.Output ≤ 2 ^ (10*b+24) ∧
      Fintype.card P.Environment ≤ 2 ^ (9*b/2+3) ∧
      Fintype.card Q.Environment ≤ 2 ^ (10*b+48) ∧
      (b : ℝ) / 1656 ≤ (P.channel.output (maximallyMixed P.Input)).vonNeumann / Real.log 2 -
        P.regularizedHolevo ∧
      10 * (b : ℝ) + 24 - Scalar.log2 3 <
        (Q.channel.output (maximallyMixed Q.Input)).vonNeumann / Real.log 2 -
        Q.regularizedHolevo ∧
      ∃ U : unitary (Matrix (P.Input × Q.Input) (P.Input × Q.Input) ℂ),
        ∀ j, ((P.channel.tensor Q.channel).output (column U j)).matrix.rank ≤ 2 ^ (10*b+30)) :
    ∃ (ρ σ : ℕ → PairState) (K : ℕ) (c : ℝ), 0 < c ∧
    (∀ k : ℕ,
      let b := 2 * k + 6
      IsFlat (ρ k).state (2 ^ (5 * b)) ∧ IsFlat (σ k).state (2 ^ (5 * b)) ∧
      (ρ k).dim ≤ 2 ^ (K * b) ∧ (σ k).dim ≤ 2 ^ (K * b) ∧
      c * b ≤ cost (ρ k).state ∧ cost (ρ k).state ≤ (K : ℝ) * b ∧
      c * b ≤ cost (σ k).state ∧ cost (σ k).state ≤ (K : ℝ) * b ∧
      0 ≤ (oneShot (joint (ρ k).state (σ k).state) : ℝ) - cost (σ k).state ∧
      (oneShot (joint (ρ k).state (σ k).state) : ℝ) - cost (σ k).state <
        6 + Scalar.log2 3 ∧ 6 + Scalar.log2 3 < (7585 : ℝ) / 1000) ∧
    Tendsto (fun k => (cost (ρ k).state + cost (σ k).state -
      (oneShot (joint (ρ k).state (σ k).state) : ℝ)) /
        min (cost (ρ k).state) (cost (σ k).state)) atTop (𝓝 1) := by

  have family (k : ℕ) := channels (2*k+6) (by omega) ⟨k+3, by omega⟩
  choose P Q h using family
  let ρ := fun k => channelState (P k)
  let σ := fun k => channelState (Q k)
  let a := fun k => cost (ρ k).state
  let s := fun k => cost (σ k).state
  let q := fun k => (oneShot (joint (ρ k).state (σ k).state) : ℝ)
  have estimates (k : ℕ) :
      (2 * (k : ℝ) + 6) / 1656 ≤ a k ∧ a k ≤ s k ∧
      0 ≤ q k - s k ∧ q k - s k < 6 + Scalar.log2 3 := by
    let b := 2*k+6
    obtain ⟨_, _, ho, _, _, _, hp, hq, U, hu⟩ := h k
    have hl : (b : ℝ) / 1656 ≤ a k := hp.trans (cost_lower (P k).channel)
    have hs : 10 * (b : ℝ) + 24 - Scalar.log2 3 < s k :=
      hq.trans_le (cost_lower (Q k).channel)
    have ha : a k ≤ ((b + 2 : ℕ) : ℝ) := cost_le_qubits (ρ k) _ ho
    have hj := (joint_upper (P k).channel (Q k).channel U _ hu).2
    rw [Nat.clog_pow _ _ (by decide)] at hj
    refine ⟨by simpa only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hl,
      ?_, excess_bound (ρ k) (σ k) b hs hj⟩
    push_cast at ha
    linarith only [ha, hs, log_three_bound, Nat.cast_nonneg (α := ℝ) b]
  refine ⟨ρ, σ, 32, 1/1656, by norm_num, ?_, fraction_limit a s q estimates⟩
  intro k
  let b := 2*k+6
  obtain ⟨hp, hq, ho, ho', he, he', _⟩ := h k
  obtain ⟨hl, ha, hx, hy⟩ := estimates k
  have hρ : (1 / 1656 : ℝ) * b ≤ a k := by
    simp only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hl]
  have hσ : s k ≤ (32 : ℝ) * b := by
    have hu : s k ≤ ((10*b+24 : ℕ) : ℝ) := cost_le_qubits (σ k) _ ho'
    push_cast at hu
    have hb : (6 : ℝ) ≤ b := by exact_mod_cast (show 6 ≤ b by dsimp [b]; omega)
    linarith only [hu, hb]
  refine ⟨hp ▸ channelState_flat (P k), hq ▸ channelState_flat (Q k), ?_, ?_,
    hρ, ha.trans hσ, hρ.trans ha, hσ, hx, hy, log_three_bound⟩
  · change Fintype.card ((P k).Output × (P k).Environment) ≤ 2 ^ (32*b)
    rw [Fintype.card_prod]
    apply (Nat.mul_le_mul ho he).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)
  · change Fintype.card ((Q k).Output × (Q k).Environment) ≤ 2 ^ (32*b)
    rw [Fintype.card_prod]
    apply (Nat.mul_le_mul ho' he').trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)

end EntanglementCost

end

-- EntanglementCost.Binary.EntropyReduction
/-! Theorem 1 conditional only on the retained-entropy estimate of Appendix A.3. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy ActualConsequences Filter Topology
open scoped Classical Matrix

private theorem deficit {x y z w : ℝ} (hx : x = y) (hz : z < w) :
    y - w < x - z := by linarith

private theorem first_deficit {x y r p z : ℝ}
    (hx : x = z + p * Real.log 2) (hy : y ≤ p - r) (hz : 0 ≤ z) :
    r ≤ x / Real.log 2 - y := by
  rw [hx, add_div, mul_div_cancel_right₀ _ Scalar.log_two_pos.ne']
  linarith only [hy,div_nonneg hz Scalar.log_two_pos.le]

private def Ready (b : ℕ) : Prop :=
  ∃ P Q : FiniteQuantumChannel,
      Fintype.card P.Input = 2 ^ (5 * b) ∧ Fintype.card Q.Input = 2 ^ (5 * b) ∧
      Fintype.card P.Output ≤ 2 ^ (b+2) ∧ Fintype.card Q.Output ≤ 2 ^ (10*b+24) ∧
      Fintype.card P.Environment ≤ 2 ^ (9*b/2+3) ∧
      Fintype.card Q.Environment ≤ 2 ^ (10*b+48) ∧
      (b : ℝ) / 1656 ≤ (P.channel.output (maximallyMixed P.Input)).vonNeumann / Real.log 2 -
        P.regularizedHolevo ∧
      10 * (b : ℝ) + 24 - Scalar.log2 3 <
        (Q.channel.output (maximallyMixed Q.Input)).vonNeumann / Real.log 2 -
        Q.regularizedHolevo ∧
      ∃ U : unitary (Matrix (P.Input × Q.Input) (P.Input × Q.Input) ℂ),
        ∀ j, ((P.channel.tensor Q.channel).output (column U j)).matrix.rank ≤ 2 ^ (10*b+30)

set_option maxHeartbeats 320000 in
private theorem ready {b : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    {B : LinearMap.BilinForm K (Labels b)} {P : Paulis B d}
    {U : Seeds b → Seeds b → unitary (Matrix d d ℂ)} {A : Factors P}
    (even : Even b) (comp : Companion P U)
    (out : Fintype.card (Output b) ≤ 2^(b+2)) (lost : Fintype.card (Lost b) ≤ 2^(9*b/2+3))
    (hm : ((selection A).output (maximallyMixed d)).vonNeumann =
      shannon law + 3*(b:ℝ)/4 * Real.log 2)
    (basis : BasisBound A U) (bound : PerSite A) : Ready b := by
  let T := FiniteQuantumChannel.ofKraus (selection A)
  let Q := FiniteQuantumChannel.ofKraus (noise U)
  have rate := selection_rate A even ((b:ℝ)/1656) bound
  have flag := shannon_nonneg law (fun i => (law_pos i).le) law_total
  have low := first_deficit hm rate flag
  have high := deficit comp.2.2.2.1 comp.2.2.2.2.1
  exact ⟨T,Q,comp.1,comp.1,out,comp.2.1.le,lost,comp.2.2.1.le,low,high,basis⟩

set_option maxHeartbeats 500000 in
theorem nearly_maximal_of_retained
    (bound : ∀ b : ℕ, 6 ≤ b → ∀ even : Even b, RetainedBound b even) :
    ∃ (ρ σ : ℕ → PairState) (K : ℕ) (c : ℝ), 0 < c ∧
    (∀ k : ℕ,
      let b := 2 * k + 6
      IsFlat (ρ k).state (2 ^ (5 * b)) ∧ IsFlat (σ k).state (2 ^ (5 * b)) ∧
      (ρ k).dim ≤ 2 ^ (K * b) ∧ (σ k).dim ≤ 2 ^ (K * b) ∧
      c * b ≤ cost (ρ k).state ∧ cost (ρ k).state ≤ (K : ℝ) * b ∧
      c * b ≤ cost (σ k).state ∧ cost (σ k).state ≤ (K : ℝ) * b ∧
      0 ≤ (oneShot (joint (ρ k).state (σ k).state) : ℝ) - cost (σ k).state ∧
      (oneShot (joint (ρ k).state (σ k).state) : ℝ) - cost (σ k).state <
        6 + Scalar.log2 3 ∧ 6 + Scalar.log2 3 < (7585 : ℝ) / 1000) ∧
    Tendsto (fun k => (cost (ρ k).state + cost (σ k).state -
      (oneShot (joint (ρ k).state (σ k).state) : ℝ)) /
        min (cost (ρ k).state) (cost (σ k).state)) atTop (𝓝 1) := by
  apply nearly_maximal_of_channels
  intro b hb even
  obtain ⟨M,N,h,R,P,U,A,rank,comp,_,out,lost,hm,basis⟩ := realization hb even
  exact ready even comp out lost hm basis (bound b hb even M N rank h R P A)

end EntanglementCost.Binary

end

open EntanglementCost Nonadditivity Filter Topology

theorem solution :
    ∃ (ρ σ : ℕ → PairState) (K : ℕ) (c : ℝ), 0 < c ∧
    (∀ k : ℕ,
      let b := 2 * k + 6
      IsFlat (ρ k).state (2 ^ (5 * b)) ∧ IsFlat (σ k).state (2 ^ (5 * b)) ∧
      (ρ k).dim ≤ 2 ^ (K * b) ∧ (σ k).dim ≤ 2 ^ (K * b) ∧
      c * b ≤ cost (ρ k).state ∧ cost (ρ k).state ≤ (K : ℝ) * b ∧
      c * b ≤ cost (σ k).state ∧ cost (σ k).state ≤ (K : ℝ) * b ∧
      0 ≤ (oneShot (joint (ρ k).state (σ k).state) : ℝ) - cost (σ k).state ∧
      (oneShot (joint (ρ k).state (σ k).state) : ℝ) - cost (σ k).state <
        6 + Scalar.log2 3 ∧ 6 + Scalar.log2 3 < (7585 : ℝ) / 1000) ∧
    Tendsto (fun k => (cost (ρ k).state + cost (σ k).state -
      (oneShot (joint (ρ k).state (σ k).state) : ℝ)) /
        min (cost (ρ k).state) (cost (σ k).state)) atTop (𝓝 1) := by
  apply Binary.nearly_maximal_of_retained
  intro b _ even
  exact Binary.retained_bound b even
