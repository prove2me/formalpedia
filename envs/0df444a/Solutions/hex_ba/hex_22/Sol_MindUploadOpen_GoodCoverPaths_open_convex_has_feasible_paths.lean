-- Prove2me | solution 1 for MindUploadOpen.GoodCoverPaths.open_convex_has_feasible_paths
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:34.540003+00:00
-- url     : https://prove2.me/submissions/366dbf1e-9b8d-4e20-84b3-a65aba21fa20

import Definitions.hex_b8.hex_28.Def_MOP_GoodCoverPaths

open MindUploadOpen.ConvexCodes MindUploadOpen.GoodCoverPaths

namespace P11Aux

def Cmp {n : ℕ} (a b : Finset (Fin n)) : Prop := a ⊆ b ∨ b ⊆ a

def Good {n : ℕ} (C : Code n) (a b : Finset (Fin n)) (k : ℕ)
    (v : ℕ → Finset (Fin n)) : Prop :=
  v 0 = a ∧ v k = b ∧ (∀ i ≤ k, v i ∈ C) ∧ (∀ i < k, Cmp (v i) (v (i + 1))) ∧
    (∀ i m j, i < m → m < j → j ≤ k → v i ∩ v j ⊆ v m)

lemma shortcut {n : ℕ} {C : Code n} {a b : Finset (Fin n)} {k : ℕ}
    {v : ℕ → Finset (Fin n)} (hg : Good C a b k v) {i j : ℕ} (hij : i < j)
    (hjk : j ≤ k) (heq : v i = v j) :
    Good C a b (k - (j - i)) (fun m => v (if m ≤ i then m else m + (j - i))) := by
  obtain ⟨h0, hk, hC, hcmp, htri⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [if_pos (Nat.zero_le _), h0]
  · dsimp only
    by_cases h : k - (j - i) ≤ i
    · rw [if_pos h]
      have e1 : k - (j - i) = i := by omega
      have e2 : j = k := by omega
      rw [e1, heq, e2, hk]
    · rw [if_neg h]
      have : k - (j - i) + (j - i) = k := by omega
      rw [this, hk]
  · intro m hm
    dsimp only
    split_ifs with h
    · exact hC m (by omega)
    · exact hC _ (by omega)
  · intro m hm
    dsimp only
    by_cases h1 : m + 1 ≤ i
    · have h2 : m ≤ i := by omega
      rw [if_pos h1, if_pos h2]
      exact hcmp m (by omega)
    · by_cases h2 : m ≤ i
      · have hm' : m = i := by omega
        rw [if_neg h1, if_pos h2]
        subst hm'
        have : m + 1 + (j - m) = j + 1 := by omega
        rw [this, heq]
        exact hcmp j (by omega)
      · rw [if_neg h1, if_neg h2]
        have : m + 1 + (j - i) = m + (j - i) + 1 := by omega
        rw [this]
        exact hcmp _ (by omega)
  · intro x m y hxm hmy hy
    dsimp only
    apply htri <;> split_ifs <;> omega

end P11Aux

open P11Aux in
theorem solution
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (h : MindUploadOpen.ConvexCodes.OpenConvex n C)
    (a b : Finset (Fin n)) (ha : a ∈ C) (hb : b ∈ C) :
    MindUploadOpen.GoodCoverPaths.HasFeasiblePath C a b := by
  classical
  obtain ⟨d, -, U, hU, hcode⟩ := h
  have ha' : a ∈ codeOf U := hcode ▸ ha
  have hb' : b ∈ codeOf U := hcode ▸ hb
  obtain ⟨x, hx⟩ := ha'
  obtain ⟨y, hy⟩ := hb'
  let L : ℝ →ᵃ[ℝ] Space d := AffineMap.lineMap x y
  let σ : ℝ → Finset (Fin n) := fun t => Finset.univ.filter (fun i => L t ∈ U i)
  have hmemσ : ∀ t i, i ∈ σ t ↔ L t ∈ U i := by
    intro t i; simp [σ]
  have hσC : ∀ t, σ t ∈ C := by
    intro t; rw [← hcode]; exact ⟨L t, fun i => (hmemσ t i).symm⟩
  have hσ0 : σ 0 = a := by
    ext i; rw [hmemσ, ← hx]; simp [L]
  have hσ1 : σ 1 = b := by
    ext i; rw [hmemσ, ← hy]; simp [L]
  have hord : ∀ i, Set.OrdConnected (L ⁻¹' U i) := fun i =>
    ((hU i).2.affine_preimage L).ordConnected
  have P1 : ∀ t1 t2 t3, t1 ≤ t2 → t2 ≤ t3 → σ t1 ∩ σ t3 ⊆ σ t2 := by
    intro t1 t2 t3 h12 h23 i hi
    rw [Finset.mem_inter, hmemσ, hmemσ] at hi
    rw [hmemσ]
    exact (hord i).out hi.1 hi.2 ⟨h12, h23⟩
  have hLc : Continuous L := AffineMap.lineMap_continuous
  have P2 : ∀ t, ∃ ε > 0, ∀ s, |s - t| < ε → σ t ⊆ σ s := by
    intro t
    have hopen : IsOpen (⋂ i ∈ σ t, L ⁻¹' U i) :=
      isOpen_biInter_finset (fun i _ => (hU i).1.preimage hLc)
    have ht : t ∈ ⋂ i ∈ σ t, L ⁻¹' U i := by
      simp only [Set.mem_iInter, Set.mem_preimage]
      intro i hi; exact (hmemσ t i).1 hi
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t ht
    refine ⟨ε, hε, fun s hs i hi => ?_⟩
    have hs' := hball (show s ∈ Metric.ball t ε by rw [Metric.mem_ball, Real.dist_eq]; exact hs)
    simp only [Set.mem_iInter, Set.mem_preimage] at hs'
    exact (hmemσ s i).2 (hs' i hi)
  let Reach : ℝ → Prop := fun w => ∃ k : ℕ, ∃ s : ℕ → ℝ, s 0 = 0 ∧ s k = w ∧
    (∀ i < k, s i ≤ s (i + 1)) ∧ (∀ i < k, Cmp (σ (s i)) (σ (s (i + 1))))
  have hR0 : Reach 0 := ⟨0, fun _ => 0, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hext : ∀ w w', Reach w → w ≤ w' → Cmp (σ w) (σ w') → Reach w' := by
    rintro w w' ⟨k, s, h0, hk, hmono, hcmp⟩ hww hc
    refine ⟨k + 1, fun i => if i ≤ k then s i else w', ?_, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases h : i < k
      · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, if_true]
        exact hmono i h
      · have : i = k := by omega
        subst this
        simp [hk, hww]
    · intro i hi
      by_cases h : i < k
      · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, if_true]
        exact hcmp i h
      · have : i = k := by omega
        subst this
        simp [hk, hc]
  let T : Set ℝ := {w | w ≤ 1 ∧ Reach w}
  have hTne : T.Nonempty := ⟨0, by norm_num, hR0⟩
  have hTbdd : BddAbove T := ⟨1, fun w hw => hw.1⟩
  have hw0le : sSup T ≤ 1 := csSup_le hTne (fun w hw => hw.1)
  obtain ⟨ε, hε, hnb⟩ := P2 (sSup T)
  obtain ⟨w, hwT, hw⟩ := exists_lt_of_lt_csSup hTne (show sSup T - ε < sSup T by linarith)
  have hwle : w ≤ sSup T := le_csSup hTbdd hwT
  have hRw0 : Reach (sSup T) := hext w (sSup T) hwT.2 hwle
    (Or.inr (hnb w (by rw [abs_lt]; constructor <;> linarith)))
  have hw01 : sSup T = 1 := by
    by_contra hne
    have hlt : sSup T < 1 := lt_of_le_of_ne hw0le hne
    have h1 : min 1 (sSup T + ε / 2) ≤ sSup T + ε / 2 := min_le_right _ _
    have h2 : sSup T < min 1 (sSup T + ε / 2) := lt_min hlt (by linarith)
    have hR' : Reach (min 1 (sSup T + ε / 2)) := hext _ _ hRw0 h2.le
      (Or.inl (hnb _ (by rw [abs_lt]; constructor <;> linarith)))
    have : min 1 (sSup T + ε / 2) ≤ sSup T := le_csSup hTbdd ⟨min_le_left _ _, hR'⟩
    linarith
  rw [hw01] at hRw0
  obtain ⟨k, s, hs0, hsk, hmono, hcmp⟩ := hRw0
  have hmono' : ∀ i j, i ≤ j → j ≤ k → s i ≤ s j := by
    intro i j hij hjk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction m with
    | zero => simp
    | succ m ih => exact le_trans (ih (by omega) (by omega)) (hmono (i + m) (by omega))
  have hP : ∃ k, ∃ v, Good C a b k v := ⟨k, fun i => σ (s i),
    by show σ (s 0) = a; rw [hs0, hσ0],
    by show σ (s k) = b; rw [hsk, hσ1],
    fun i _ => hσC _, fun i hi => hcmp i hi,
    fun i m j him hmj hjk => P1 _ _ _ (hmono' i m him.le (by omega)) (hmono' m j hmj.le hjk)⟩
  obtain ⟨v, hv⟩ := Nat.find_spec hP
  have hinj : ∀ i j, i ≤ Nat.find hP → j ≤ Nat.find hP → v i = v j → i = j := by
    intro i j hi hj he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := shortcut hv h hj he
      exact Nat.find_min hP (show Nat.find hP - (j - i) < Nat.find hP by omega) ⟨_, this⟩
    · have := shortcut hv h hi he.symm
      exact Nat.find_min hP (show Nat.find hP - (i - j) < Nat.find hP by omega) ⟨_, this⟩
  refine ⟨Nat.find hP, fun i => v i.val, hv.1, hv.2.1, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hinj _ _ (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hij)
  · refine ⟨fun i => hv.2.2.1 _ (Nat.lt_succ_iff.mp i.isLt), fun i => ?_,
      fun i m j him hmj => hv.2.2.2.2 _ _ _ him hmj (Nat.lt_succ_iff.mp j.isLt)⟩
    show Adjacent (v i.castSucc.val) (v i.succ.val)
    rw [Fin.coe_castSucc, Fin.val_succ]
    have hc := hv.2.2.2.1 i.val i.isLt
    have hne : v i.val ≠ v (i.val + 1) := fun he => by
      have := hinj _ _ (by have := i.isLt; omega) (by have := i.isLt; omega) he
      omega
    rcases hc with h | h
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, Ne.symm hne⟩
