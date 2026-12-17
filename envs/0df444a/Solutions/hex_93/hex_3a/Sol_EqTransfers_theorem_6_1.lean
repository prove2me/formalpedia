-- Prove2me | solution 1 for EqTransfers.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:10:54.96848+00:00
-- url     : https://prove2.me/submissions/1f5ccb0e-c814-490f-ab35-54ada74ec920

import Theorems.hex_ad.hex_d2.Thm_EqTransfers_lemma_5_1
import Theorems.hex_e9.hex_1b.Thm_EqTransfers_lemma_B_2
import Theorems.hex_51.hex_58.Thm_EqTransfers_lemma_5_7
import Theorems.hex_f5.hex_cd.Thm_EqTransfers_lemma_6_2
import Theorems.hex_7d.hex_e5.Thm_EqTransfers_lemma_6_3
import Theorems.hex_ea.hex_31.Thm_EqTransfers_lemma_6_4
open EqTransfers Finset
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

private theorem uniform_ok (α : Type*) [Fintype α] [Nonempty α] :
    AGT.IsLottery (uniformLottery α) := by
  constructor
  · intro a; dsimp [uniformLottery]; positivity
  · simp [uniformLottery, nsmul_eq_mul, Fintype.card_ne_zero]

private theorem proj_spec {α : Type*} [Fintype α] [Nonempty α] (v : α → ℝ) :
    AGT.IsLottery (projSimplex v) ∧ ∀ z, AGT.IsLottery z →
      ∑ a, (projSimplex v a - v a)^2 ≤ ∑ a, (z a - v a)^2 := by
  apply Classical.epsilon_spec (p := fun y : α → ℝ => AGT.IsLottery y ∧ ∀ z, AGT.IsLottery z → ∑ a, (y a-v a)^2 ≤ ∑ a, (z a-v a)^2)
  obtain ⟨z,hz,hm⟩ := (isCompact_stdSimplex ℝ α).exists_isMinOn
    ⟨uniformLottery α, uniform_ok α⟩ (f := fun z => ∑ a, (z a - v a)^2) (by fun_prop)
  exact ⟨z,hz,fun w hw => hm hw⟩

private theorem mass_one (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) :
    ∑ a, AGT.profileProb π a = 1 := by
  change (∑ s : ∀ j,S j, ∏ j, π j (s j)) = 1
  rw [← Fintype.prod_sum]
  simp_rw [fun j => (hπ j).2, prod_const_one]


private theorem explore_ok {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (π : ∀ i,S i → ℝ) (hp : AGT.IsMixedProfile π) :
    AGT.IsMixedProfile (explore γ π) := by
  intro i
  constructor
  · intro a; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) ((hp i).1 a)) (by positivity)
  · simp [explore,sum_add_distrib,← mul_sum,(hp i).2,nsmul_eq_mul, Fintype.card_ne_zero, mul_div_cancel₀]

private theorem alg_ok (nbr : Fin N → Finset (Fin N)) (V : ∀ i j,S i → S j → ℝ)
    (η γ : ℝ) (T : ℕ) (w : Fin T → ∀ i,S i) (t : ℕ) :
    AGT.IsMixedProfile (alg1Pi nbr V η γ T w t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _|_|t
    · exact fun i => uniform_ok _
    · exact fun i => uniform_ok _
    · rw [alg1Pi]; split
      · exact fun i => (proj_spec _).1
      · exact ih _ (by omega)

section
variable (nbr : Fin N → Finset (Fin N)) (V : ∀ i j,S i → S j → ℝ) (η γ : ℝ)
local notation "run" => alg1Pi nbr V η γ
local notation "prob" => alg1Prob nbr V η γ
local notation "E" => alg1Expect nbr V η γ
private theorem snoc_state (T : ℕ) (w : Fin T → ∀ i,S i) (s : ∀ i,S i) (t : ℕ) (ht : t ≤ T+1) :
    run (T+1) (Fin.snoc w s) t = run T w t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _|_|t
    · rfl
    · rfl
    · simp only [alg1Pi, dif_pos (show t < T+1 by omega), dif_pos (show t < T by omega)]
      rw [ih _ (by omega) (by omega)]
      have hidx : (⟨t, by omega⟩ : Fin (T+1)) = (⟨t, by omega⟩ : Fin T).castSucc := rfl
      rw [hidx, Fin.snoc_castSucc]

private theorem snoc_prob (T : ℕ) (w : Fin T → ∀ i,S i) (s : ∀ i,S i) :
    prob (T+1) (Fin.snoc w s) =
      prob T w * AGT.profileProb (explore γ (run T w (T+1))) s := by
  rw [alg1Prob,Fin.prod_univ_castSucc]
  simp only [Fin.val_last, Fin.snoc_last, Fin.val_castSucc, Fin.snoc_castSucc]
  rw [snoc_state nbr V η γ _ _ _ _ le_rfl]
  congr 1
  apply prod_congr rfl; intro k _
  rw [snoc_state nbr V η γ _ _ _ _ (by omega)]

private theorem exp_snoc (T : ℕ) (f : (Fin (T+1) → ∀ i,S i) → ℝ) :
    E (T+1) f = E T (fun w => ∑ s, AGT.profileProb (explore γ (run T w (T+1))) s * f (Fin.snoc w s)) := by
  unfold alg1Expect
  rw [← (Fin.snocEquiv (fun _ : Fin (T+1) => ∀ i,S i)).sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl; intro w _
  rw [mul_sum]
  apply sum_congr rfl; intro s _
  change prob (T+1) (Fin.snoc w s) * _ = _
  rw [snoc_prob, mul_assoc]; rfl

private theorem condExp (hγ : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) (k : Fin T)
    (F : (∀ i,S i → ℝ) → (∀ i,S i) → ℝ) :
    E T (fun w => F (run T w (k.val+1)) (w k)) =
      E T (fun w => ∑ s, AGT.profileProb (explore γ (run T w (k.val+1))) s * F (run T w (k.val+1)) s) := by
  induction T with
  | zero => exact Fin.elim0 k
  | succ T ih =>
    rw [exp_snoc, exp_snoc]
    have hm (w : Fin T → ∀ i,S i) := mass_one _ (explore_ok hγ hγ1 _ (alg_ok nbr V η γ T w (T+1)))
    by_cases hk : k.val < T
    · let l : Fin T := ⟨k.val,hk⟩
      have he : k = l.castSucc := Fin.ext rfl
      rw [he]
      simp only [Fin.val_castSucc,Fin.snoc_castSucc,snoc_state nbr V η γ T _ _ _ (by omega : l.val+1 ≤ T+1),
        ← sum_mul, hm, one_mul]
      exact ih l
    · have he : k = Fin.last T := Fin.ext (by simp; omega)
      subst k
      simp only [Fin.val_last, Fin.snoc_last,snoc_state nbr V η γ T _ _ _ le_rfl, ← sum_mul, hm, one_mul]

private theorem exp_one (hγ : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) : E T (fun _ => 1) = 1 := by
  induction T with
  | zero => simp [alg1Expect,alg1Prob]
  | succ T ih =>
    rw [exp_snoc]; simpa only [mul_one, fun w => mass_one _ (explore_ok hγ hγ1 _ (alg_ok nbr V η γ T w (T+1)))] using ih

private theorem prob_nn (hγ : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) (w : Fin T → ∀ i,S i) : 0 ≤ prob T w :=
  prod_nonneg fun k _ => prod_nonneg fun i _ =>
    ((explore_ok hγ hγ1 _ (alg_ok nbr V η γ T w (k.val+1))) i).1 _
end

private theorem proj_first {α : Type*} [Fintype α] [Nonempty α] (v z : α → ℝ)
    (hz : AGT.IsLottery z) :
    ∑ a, (v a - projSimplex v a) * (z a - projSimplex v a) ≤ 0 := by
  classical
  let y := projSimplex v
  let L := ∑ a, (v a - y a) * (z a - y a)
  let Q := ∑ a, (z a - y a)^2
  change L ≤ 0
  by_contra! hL
  have hQ : 0 ≤ Q := sum_nonneg fun a _ => sq_nonneg _
  let t := min 1 (L / (Q+1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hL (by positivity))
  have ht1 : t ≤ 1 := min_le_left .. 
  have htQ : t * (Q+1) ≤ L := (le_div_iff₀ (by positivity : 0 < Q+1)).mp (min_le_right ..)
  have hz' : (1-t) • y + t • z ∈ stdSimplex ℝ α :=
    convex_stdSimplex ℝ α (proj_spec v).1 hz (sub_nonneg.mpr ht1) ht.le (by ring)
  have hm := (proj_spec v).2 _ hz'
  have he : ∑ a, (((1-t) • y + t • z) a - v a)^2 =
      (∑ a, (y a - v a)^2) - (2*t)*L + t^2*Q := by
    simp only [L, Q, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl; intro a _; ring
  rw [he] at hm
  change (∑ a, (y a - v a)^2) ≤ _ at hm
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr htQ), mul_pos ht hL]

private theorem bounds (u : Fin N → (∀ i, S i) → ℝ) (hu : IsUnitGame u)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (i : Fin N) :
    0 ≤ AGT.expectedPayoff u π i ∧ AGT.expectedPayoff u π i ≤ 1 := by
  have hw (s : ∀ j,S j) : 0 ≤ AGT.profileProb π s := prod_nonneg fun j _ => (hπ j).1 _
  constructor
  · exact sum_nonneg fun s _ => mul_nonneg (hw s) (hu i s).1
  · rw [← mass_one π hπ]
    exact sum_le_sum fun s _ => mul_le_of_le_one_right (hw s) (hu i s).2

private theorem nonnegTransfer (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (hπ : AGT.IsMixedProfile π) : IsPaymentPlan (transferPayment u π) := by
  classical
  intro k i _
  let w := fun a : ∀ j, S j => (∏ j ∈ univ.erase i, π j (a j)) * u k a
  have factor (s : S i → ℝ) :
      AGT.expectedPayoff u (Function.update π i s) k = ∑ a, s (a i) * w a := by
    apply sum_congr rfl; intro a _
    unfold AGT.profileProb
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_assoc]
    congr 2
    apply prod_congr rfl; intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have he : AGT.expectedPayoff u π k =
      ∑ c, π i c * AGT.expectedPayoff u (unilDev π i c) k := by
    have h0 := factor (π i)
    simp only [Function.update_eq_self] at h0
    rw [h0]
    simp_rw [unilDev, factor, mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro a _
    simp [pureLottery, mul_ite, ite_mul, eq_comm]
  apply sub_nonneg.mpr
  calc
    pairDevMin u π k i = ∑ c, π i c * pairDevMin u π k i := by rw [← sum_mul, (hπ i).2, one_mul]
    _ ≤ _ := he ▸ sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ c)) ((hπ i).1 c)

private theorem meanDevs (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (k i : Fin N) :
    AGT.expectedPayoff u π k = ∑ c, π i c * AGT.expectedPayoff u (unilDev π i c) k := by
  classical
  let w := fun a : ∀ j, S j => (∏ j ∈ univ.erase i, π j (a j)) * u k a
  have factor (s : S i → ℝ) :
      AGT.expectedPayoff u (Function.update π i s) k = ∑ a, s (a i) * w a := by
    apply sum_congr rfl; intro a _
    unfold AGT.profileProb
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_assoc]
    congr 2
    apply prod_congr rfl; intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have h0 := factor (π i)
  simp only [Function.update_eq_self] at h0
  rw [h0]
  simp_rw [unilDev, factor, mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro a _
  simp [pureLottery, mul_ite, ite_mul, eq_comm]

private theorem pureGap (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (i : Fin N) (c : S i) :
    AGT.expectedPayoff u (unilDev π i c) i -
      (AGT.expectedPayoff u π i + ∑ j ∈ univ.erase i, transferPayment u π j i) ≤
      (∑ j, AGT.expectedPayoff u (unilDev π i c) j) - socialWelfare u π := by
  classical
  have hm : ∑ j ∈ univ.erase i, pairDevMin u π j i ≤
      ∑ j ∈ univ.erase i, AGT.expectedPayoff u (unilDev π i c) j :=
    sum_le_sum fun j _ => inf'_le _ (mem_univ c)
  unfold socialWelfare transferPayment
  rw [sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (AGT.expectedPayoff u π) (mem_univ i)]
  linarith


private theorem normNN (x : ∀ i,S i → ℝ) : 0 ≤ sqNorm x :=
  sum_nonneg fun i _ => sum_nonneg fun a _ => sq_nonneg _

private theorem cs (x y : ∀ i,S i → ℝ) : pInner x y ≤ eNorm x * eNorm y := by
  simpa only [Fintype.sum_sigma,pInner,eNorm,sqNorm] using Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun a : Σ i,S i => x a.1 a.2) (fun a => y a.1 a.2)

private theorem diameter (x y : ∀ i,S i → ℝ) (hx : AGT.IsMixedProfile x) (hy : AGT.IsMixedProfile y) :
    eNorm (x-y) ≤ Real.sqrt (2*N) := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin N, (2 : ℝ) := by
      apply sum_le_sum; intro i _
      have le1 (z : S i → ℝ) (hz : AGT.IsLottery z) (a : S i) : z a ≤ 1 :=
        hz.2 ▸ single_le_sum (f := z) (fun b _ => hz.1 b) (mem_univ a)
      calc
        _ ≤ ∑ a, (x i a + y i a) := by
          apply sum_le_sum; intro a _
          change (x i a-y i a)^2 ≤ _
          nlinarith [mul_nonneg ((hx i).1 a) (sub_nonneg.mpr (le1 _ (hx i) a)),
            mul_nonneg ((hy i).1 a) (sub_nonneg.mpr (le1 _ (hy i) a)),mul_nonneg ((hx i).1 a) ((hy i).1 a)]
        _ = _ := by rw [sum_add_distrib,(hx i).2,(hy i).2]; norm_num
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

private theorem shiftDot (f : ∀ i,S i → ℝ) (c : Fin N → ℝ)
    (x y : ∀ i,S i → ℝ) (hx : AGT.IsMixedProfile x) (hy : AGT.IsMixedProfile y) :
    pInner (fun i a => f i a - c i) (x-y) = pInner f (x-y) := by
  apply sum_congr rfl; intro i _
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,← mul_sum,(hx i).2,(hy i).2,sub_self,mul_zero,sub_zero]

private theorem projDist (v z : ∀ i,S i → ℝ) (hz : AGT.IsMixedProfile z) :
    sqNorm ((fun i => projSimplex (v i)) - z) ≤ sqNorm (v-z) := by
  apply sum_le_sum; intro i _
  have h := proj_first (v i) (z i) (hz i)
  have he : (∑ a, (v i a-z i a)^2) - (∑ a, (projSimplex (v i) a-z i a)^2) =
      (∑ a, (v i a-projSimplex (v i) a)^2) - 2*(∑ a, (v i a-projSimplex (v i) a)*(z i a-projSimplex (v i) a)) := by
    simp only [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro a _; ring
  change (∑ a, (projSimplex (v i) a-z i a)^2) ≤ _
  change _ ≤ (∑ a, (v i a-z i a)^2)
  linarith [show 0 ≤ ∑ a, (v i a-projSimplex (v i) a)^2 from sum_nonneg fun _ _ => sq_nonneg _]

private theorem finiteBound (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hp : IsPolymatrix u nbr V) (hs : IsSymmetricNbr nbr)
    (T : ℕ) (hT : 1 ≤ T) (γ η : ℝ) (hg : 0 < γ) (hg1 : γ ≤ 1) (hη : 0 < η)
    (hstep : η ≤ 1 / (2 * (N : ℝ) * (maxActions S : ℝ))) :
        ∃ t ∈ Finset.Icc 1 T,
          (∀ w : Fin T → (∀ i, S i),
            Compatibility u (alg1Pi nbr V η γ T w t)
              (transferPayment u (alg1Pi nbr V η γ T w t))) ∧
          ∀ i : Fin N,
            alg1Expect nbr V η γ T (fun w =>
              ⨆ c : S i,
                (AGT.expectedPayoff u (unilDev (alg1Pi nbr V η γ T w t) i c) i -
                  (AGT.expectedPayoff u (alg1Pi nbr V η γ T w t) i +
                    ∑ j ∈ univ.erase i, transferPayment u (alg1Pi nbr V η γ T w t) j i))) ≤
              18 * Real.sqrt ((N : ℝ) / (4 * η * (T : ℝ)) +
                η / (2 * γ) * (N : ℝ) ^ 4 * (maxActions S : ℝ) ^ 3 +
                4 * (N : ℝ) ^ 4 * (maxActions S : ℝ) ^ 2 * γ) := by
  classical
  let A : ℝ := maxActions S
  let β : ℝ := N*A
  have hβ : 0 < β := by
    by_contra! hz
    have he : β = 0 := le_antisymm hz (by dsimp [β,A]; positivity)
    change η ≤ 1/(2*(N:ℝ)*A) at hstep
    rw [mul_assoc,show (N:ℝ)*A = 0 from he] at hstep
    simp at hstep; linarith
  have hN1 : (1:ℝ) ≤ N := by
    by_contra! h
    have hn : N < 1 := by exact_mod_cast h
    have : N = 0 := by omega
    dsimp [β] at hβ; simp [this] at hβ
  let obj (x z : ∀ i,S i → ℝ) := socialWelfare u z - 2*β*sqNorm (z-x)
  have ex (x : ∀ i,S i → ℝ) : ∃ z, AGT.IsMixedProfile z ∧ ∀ w, AGT.IsMixedProfile w → obj x w ≤ obj x z := by
    have hc : IsCompact {r : ∀ j,S j → ℝ | AGT.IsMixedProfile r} :=
      isCompact_pi_infinite fun j => isCompact_stdSimplex ℝ (S j)
    obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨uniformProfile,fun i => uniform_ok _⟩ (f := obj x)
      (by unfold obj socialWelfare sqNorm AGT.expectedPayoff AGT.profileProb; simp only [Pi.sub_apply]; fun_prop)
    exact ⟨z,hz,fun w hw => hm hw⟩
  choose μ hμ hmax using ex
  let M := fun x => obj x (μ x)
  let D := fun x => sqNorm (μ x-x)
  let G := fun x => gradSW u x
  let est := estimate nbr V γ
  let dot := fun x s => pInner (est x s) (μ x-x)
  have hM (x : ∀ i,S i → ℝ) (hx : AGT.IsMixedProfile x) : 0 ≤ M x ∧ M x ≤ N := by
    have h := hmax x x hx
    simp only [obj,sub_self,sqNorm,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,mul_zero,sub_zero] at h
    change _ ∧ socialWelfare u (μ x) - 2*β*D x ≤ _
    refine ⟨le_trans ?_ (hmax x x hx), ?_⟩
    · simpa [obj,sqNorm] using (show 0 ≤ socialWelfare u x from sum_nonneg fun i _ => (bounds u hp.2.2.2 x hx i).1)
    · have hu : socialWelfare u (μ x) ≤ N := by
        simpa [socialWelfare] using sum_le_sum (s := univ) fun i _ => (bounds u hp.2.2.2 _ (hμ x) i).2
      nlinarith [mul_nonneg hβ.le (normNN (μ x-x))]
  have yone (x : ∀ i,S i → ℝ) (s : ∀ i,S i) :
      M x + 4*β*η*dot x s - 2*β*η^2*sqNorm (est x s) ≤ M (alg1Step nbr V η γ x s) := by
    let y := alg1Step nbr V η γ x s
    have hd := projDist (x+η • est x s) (μ x) (hμ x)
    change sqNorm (y-μ x) ≤ sqNorm (x + η • est x s - μ x) at hd
    have hswap : sqNorm (y-μ x) = sqNorm (μ x-y) := by
      unfold sqNorm; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro a _; simp; ring
    have he : sqNorm (x + η • est x s - μ x) =
        D x - 2*η*dot x s + η^2*sqNorm (est x s) := by
      dsimp only [D,dot,sqNorm,pInner]
      simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro a _; simp; ring
    rw [hswap,he] at hd
    apply le_trans _ (hmax y (μ x) (hμ x))
    change (socialWelfare u (μ x)-2*β*D x) + _ - _ ≤ socialWelfare u (μ x)-2*β*sqNorm (μ x-y)
    nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hd)]
  have dotBound (x : ∀ i,S i → ℝ) (hx : AGT.IsMixedProfile x) :
      β*D x - 4*β*γ*N^2 ≤ ∑ s, AGT.profileProb (explore γ x) s * dot x s := by
    let p := explore γ x
    have hp' := explore_ok hg hg1 x hx
    let c := fun i => (∑ j ∈ nbr i, ∑ b : S j, (univ.inf' univ_nonempty (fun a => V j i b a))*p j b) +
      ∑ j ∈ univ.erase i, ∑ k ∈ (nbr j).erase i, ∑ b : S j, ∑ a : S k, V j k b a * p j b * p k a
    have hdot : (∑ s, AGT.profileProb p s * dot x s) = pInner (G p) (μ x-x) := by
      rw [← shiftDot (G p) c _ _ (hμ x) hx]
      simp only [dot,pInner,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      rw [sum_comm]; apply sum_congr rfl; intro a _
      simp only [← mul_assoc, ← sum_mul]
      rw [show (∑ s, AGT.profileProb p s * est x s i a) = _ from lemma_6_3 u nbr V hp hs γ hg hg1 x hx i a]
      dsimp only [c,G,p]; ring
    rw [hdot]
    obtain ⟨b,hb⟩ := (lemma_5_7 u nbr V hp x p hx hp').1
    let r := G p - G x - (fun i (_ : S i) => b i)
    have hcorr : pInner (G p) (μ x-x) = pInner (G x) (μ x-x) + pInner r (μ x-x) := by
      rw [← shiftDot (G p) b _ _ (hμ x) hx]
      unfold pInner
      simp only [← sum_add_distrib]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro a _; simp [r]; ring
    have hn : eNorm (p-x) = γ * eNorm (uniformProfile-x) := by
      have he : sqNorm (p-x) = γ^2*sqNorm (uniformProfile-x) := by
        unfold sqNorm; simp only [mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro a _
        simp [p,explore,uniformProfile,uniformLottery,div_eq_mul_inv]; ring
      rw [eNorm, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg.le]; rfl
    have hu : AGT.IsMixedProfile (uniformProfile (S := S)) := fun i => uniform_ok _
    have hd := diameter _ _ (hμ x) hx
    have hd' := diameter _ _ hu hx
    have hcs := cs (-r) (μ x-x)
    have hnneg : eNorm (-r) = eNorm r := by simp [eNorm,sqNorm]
    have hip : pInner (-r) (μ x-x) = -pInner r (μ x-x) := by simp [pInner,Finset.sum_neg_distrib]
    rw [hnneg,hip] at hcs
    change eNorm r ≤ 2*β*eNorm (p-x) at hb
    rw [hn] at hb
    have hh : -pInner r (μ x-x) ≤ 2*β*(γ*Real.sqrt (2*N))*Real.sqrt (2*N) :=
      hcs.trans (mul_le_mul (hb.trans (by gcongr)) hd (Real.sqrt_nonneg _) (by positivity))
    have hsm := (abs_le.mp (lemma_5_7 u nbr V hp x (μ x) hx (hμ x)).2).2
    change socialWelfare u (μ x)-socialWelfare u x-pInner (G x) (μ x-x) ≤ β*D x at hsm
    have hbase := hmax x x hx
    change socialWelfare u x-2*β*sqNorm (x-x) ≤ socialWelfare u (μ x)-2*β*D x at hbase
    simp [sqNorm] at hbase
    rw [hcorr]
    have hn2 : (N:ℝ) ≤ (N:ℝ)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sub_nonneg.mpr hN1)]
    nlinarith [mul_nonneg (mul_nonneg hβ.le hg.le) (sub_nonneg.mpr hn2),
      congrArg (fun z : ℝ => β*γ*z) (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*N))]
  let X := fun t w => alg1Pi nbr V η γ T w t
  let H := Fin T → (∀ j,S j)
  let P := alg1Prob nbr V η γ T
  let E := fun f : H → ℝ => alg1Expect nbr V η γ T f
  have mono {f g : H → ℝ} (h : ∀ w, f w ≤ g w) : E f ≤ E g :=
    sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (prob_nn nbr V η γ hg hg1 T w)
  have cp (b : ℝ) : E (fun _ => b) = b := by
    have hm := exp_one nbr V η γ hg hg1 T
    simp only [alg1Expect,mul_one] at hm
    change ∑ w, P w*b = b
    rw [← sum_mul,show ∑ w,P w = 1 from hm,one_mul]
  have ad (f g : H → ℝ) : E (fun w => f w + g w) = E f + E g := by simp [E,alg1Expect,mul_add,sum_add_distrib]
  have su (f g : H → ℝ) : E (fun w => f w - g w) = E f - E g := by simp [E,alg1Expect,mul_sub,sum_sub_distrib]
  have sc (b : ℝ) (f : H → ℝ) : E (fun w => b*f w) = b*E f := by simp [E,alg1Expect,mul_sum,mul_left_comm]
  let W := fun n => E (fun w => M (X (n+1) w))
  have w0 : 0 ≤ W 0 := (cp 0).symm.le.trans (mono (fun w => (hM _ (alg_ok nbr V η γ T w 1)).1))
  have wT : W T ≤ N := (mono (fun w => (hM _ (alg_ok nbr V η γ T w (T+1))).2)).trans (cp N).le
  have hT0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨n,hn,hstepM⟩ : ∃ n ∈ range T, W (n+1)-W n ≤ N/T := by
    by_contra! hn
    have hsum := sum_lt_sum_of_nonempty (show (range T).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) hn
    rw [sum_range_sub] at hsum
    simp only [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hT0.ne'] at hsum
    linarith
  let k : Fin T := ⟨n,mem_range.mp hn⟩
  let x := X (n+1)
  let d := fun w => D (x w)
  let dotW := fun w : H => dot (x w) (w k)
  let vW := fun w : H => sqNorm (est (x w) (w k))
  have hx (w : H) : AGT.IsMixedProfile (x w) := alg_ok nbr V η γ T w _
  have hd : β*E d - 4*β*γ*N^2 ≤ E dotW := by
    have he := condExp nbr V η γ hg hg1 T k dot
    change E dotW = E (fun w => ∑ s, AGT.profileProb (explore γ (x w)) s * dot (x w) s) at he
    rw [he, ← cp (4*β*γ*N^2), ← sc, ← su]
    exact mono (fun w => dotBound _ (hx w))
  have hv : E vW ≤ A^2 * (N:ℝ)^3 / γ := by
    have h := lemma_6_2 u nbr V hp hs T γ η hg hg1 hη k
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)] at h
    norm_num [Real.rpow_natCast] at h
    exact h
  have hinc : W n + 4*β*η*E dotW - 2*β*η^2*E vW ≤ W (n+1) := by
    change E _ + _ - _ ≤ E _
    rw [← sc, ← sc, ← ad, ← su]
    apply mono; intro w
    have he : X (n+1+1) w = alg1Step nbr V η γ (x w) (w k) := by
      change alg1Pi nbr V η γ T w (n+2) = _
      rw [alg1Pi, dif_pos (mem_range.mp hn)]
    rw [he]; exact yone _ _
  let R := (N:ℝ)/(4*η*T) + η/(2*γ)*(N:ℝ)^4*A^3 + 4*(N:ℝ)^4*A^2*γ
  have hD : β^2 * E d ≤ R := by
    have hcalc : (4*η)*(β^2*E d) ≤ N/T + (4*β*η)*(4*β*γ*N^2) + (2*β*η^2)*(A^2*N^3/γ) := by
      nlinarith [mul_nonneg (show 0 ≤ 4*β*η by positivity) (sub_nonneg.mpr hd),
        mul_nonneg (show 0 ≤ 2*β*η^2 by positivity) (sub_nonneg.mpr hv)]
    have eq : (4*η)*R = N/T + (4*β*η)*(4*β*γ*N^2) + (2*β*η^2)*(A^2*N^3/γ) := by
      dsimp [R,β]; field_simp; ring
    rw [← eq] at hcalc
    exact le_of_mul_le_mul_left hcalc (by positivity)
  let normW := fun w => eNorm (μ (x w) - x w)
  have hvnorm : (E normW)^2 ≤ E d := by
    have hn (w) : (normW w)^2 = d w := Real.sq_sqrt (normNN _)
    have hsq : ∀ w : H, 0 ≤ d w - (2*E normW)*(normW w) + (E normW)^2 := by
      intro w; rw [← hn]; nlinarith [sq_nonneg (normW w - E normW)]
    have ha := mono hsq
    rw [cp,ad,su,sc,cp] at ha
    linarith
  have hgap : β*E normW ≤ Real.sqrt R :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hvnorm)])
  refine ⟨n+1, mem_Icc.mpr ⟨by omega,by have := mem_range.mp hn; omega⟩, ?_, ?_⟩
  · intro w
    exact (lemma_5_1 u nbr V hp _ (hx w) _ (nonnegTransfer u _ (hx w))).2 fun _ _ _ => le_rfl
  intro i
  change E _ ≤ 18 * Real.sqrt R
  apply le_trans _ (show (18*β)*E normW ≤ 18*Real.sqrt R by linarith)
  rw [← sc]; apply mono; intro w
  apply ciSup_le; intro c
  apply (pureGap u _ i c).trans
  have hz : AGT.IsLottery (pureLottery c) :=
    ⟨fun a => by simp [pureLottery]; split <;> norm_num, by simp [pureLottery]⟩
  have hg := lemma_6_4 u nbr V hp (x w) (hx w) (μ (x w)) (hμ _) (hmax _) i _ hz
  have hmean : socialWelfare u (x w) = ∑ a, gradSW u (x w) i a * x w i a := by
    unfold socialWelfare
    simp_rw [lemma_B_2 u _ (hx w),sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro j _
    simpa only [mul_comm] using meanDevs u (x w) j i
  rw [← lemma_B_2 u _ (hx w), hmean]
  simpa [pureLottery,mul_sub,sum_sub_distrib,mul_ite] using hg
theorem solution :
    (∀ (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
        (V : ∀ i j, S i → S j → ℝ), IsPolymatrix u nbr V → IsSymmetricNbr nbr →
      ∀ (T : ℕ), 1 ≤ T → ∀ (γ η : ℝ), 0 < γ → γ ≤ 1 → 0 < η →
        η ≤ 1 / (2 * (N : ℝ) * (maxActions S : ℝ)) →
        ∃ t ∈ Finset.Icc 1 T,
          (∀ w : Fin T → (∀ i, S i),
            Compatibility u (alg1Pi nbr V η γ T w t)
              (transferPayment u (alg1Pi nbr V η γ T w t))) ∧
          ∀ i : Fin N,
            alg1Expect nbr V η γ T (fun w =>
              ⨆ c : S i,
                (AGT.expectedPayoff u (unilDev (alg1Pi nbr V η γ T w t) i c) i -
                  (AGT.expectedPayoff u (alg1Pi nbr V η γ T w t) i +
                    ∑ j ∈ univ.erase i, transferPayment u (alg1Pi nbr V η γ T w t) j i))) ≤
              18 * Real.sqrt ((N : ℝ) / (4 * η * (T : ℝ)) +
                η / (2 * γ) * (N : ℝ) ^ 4 * (maxActions S : ℝ) ^ 3 +
                4 * (N : ℝ) ^ 4 * (maxActions S : ℝ) ^ 2 * γ)) ∧
    (∀ c : ℝ, 0 < c → c ≤ 1 / (2 * (N : ℝ) * (maxActions S : ℝ)) →
      ∃ C : ℝ, ∀ (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
          (V : ∀ i j, S i → S j → ℝ), IsPolymatrix u nbr V → IsSymmetricNbr nbr →
        ∀ (T : ℕ), 1 ≤ T →
          ∃ t ∈ Finset.Icc 1 T,
            (∀ w : Fin T → (∀ i, S i),
              Compatibility u
                (alg1Pi nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3)) ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t)
                (transferPayment u
                  (alg1Pi nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3)) ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t))) ∧
            ∀ i : Fin N,
              alg1Expect nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3)) ((T : ℝ) ^ (-(1 : ℝ) / 3)) T
                (fun w =>
                  ⨆ c' : S i,
                    (AGT.expectedPayoff u (unilDev (alg1Pi nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3))
                        ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t) i c') i -
                      (AGT.expectedPayoff u (alg1Pi nbr V (c * (T : ℝ) ^ (-(2 : ℝ) / 3))
                          ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t) i +
                        ∑ j ∈ univ.erase i, transferPayment u (alg1Pi nbr V
                          (c * (T : ℝ) ^ (-(2 : ℝ) / 3)) ((T : ℝ) ^ (-(1 : ℝ) / 3)) T w t) j i))) ≤
                C * (T : ℝ) ^ (-(1 : ℝ) / 6)) := by
  constructor
  · exact finiteBound
  · intro c hc hcmax
    let A : ℝ := maxActions S
    let K := (N:ℝ)/(4*c) + c/2*(N:ℝ)^4*A^3 + 4*(N:ℝ)^4*A^2
    refine ⟨18*Real.sqrt K, ?_⟩
    intro u nbr V hp hs T hT
    have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
    have ht : (0:ℝ) < T := by linarith
    let y := (T:ℝ)^(-(1:ℝ)/6)
    have hy : 0 < y := Real.rpow_pos_of_pos ht _
    have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
    have powid (n : ℕ) : y^n = (T:ℝ)^((-(1:ℝ)/6)*n) := (Real.rpow_mul_natCast ht.le _ _).symm
    have he2 : (T:ℝ)^(-(1:ℝ)/3) = y^2 := by rw [powid]; norm_num
    have he4 : (T:ℝ)^(-(2:ℝ)/3) = y^4 := by rw [powid]; norm_num
    have he6 : y^6 = (T:ℝ)⁻¹ := by rw [powid]; norm_num; exact Real.rpow_neg_one _
    rw [he4,he2]
    obtain ⟨t,ht',hcomp,hbound⟩ := finiteBound u nbr V hp hs T hT (y^2) (c*y^4) (by positivity)
      (pow_le_one₀ hy.le hy1) (by positivity) ((mul_le_of_le_one_right hc.le (pow_le_one₀ hy.le hy1)).trans hcmax)
    refine ⟨t,ht',hcomp,fun i => (hbound i).trans_eq ?_⟩
    change 18*Real.sqrt ((N:ℝ)/(4*(c*y^4)*T)+(c*y^4)/(2*y^2)*(N:ℝ)^4*A^3+4*(N:ℝ)^4*A^2*y^2) =
      18*Real.sqrt K*y
    have heT : (T:ℝ) = (y^6)⁻¹ := by rw [he6, inv_inv]
    have he : (N:ℝ)/(4*(c*y^4)*T)+(c*y^4)/(2*y^2)*(N:ℝ)^4*A^3+4*(N:ℝ)^4*A^2*y^2 = y^2*K := by
      dsimp only [K]; rw [heT]; field_simp
    rw [he,Real.sqrt_mul (sq_nonneg y),Real.sqrt_sq hy.le]; ring
