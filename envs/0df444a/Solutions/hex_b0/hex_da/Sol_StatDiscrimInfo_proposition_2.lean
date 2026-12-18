-- Prove2me | solution 1 for StatDiscrimInfo.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:03:22.441176+00:00
-- url     : https://prove2.me/submissions/7c4833df-52c4-4faf-84bc-217cf543a92f

import Mathlib
import Definitions.hex_cc.hex_f1.Def_StatDiscrimInfo_Prop1Properties
import Definitions.hex_99.hex_65.Def_StatDiscrimInfo_NarrowsGap
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder
import Theorems.hex_19.hex_7d.Thm_StatDiscrimInfo_proposition_1

namespace StatDiscrimInfo

/-- distribution on `Fin 2` with mass `x` on type `1` -/
noncomputable def P2dist (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : FullSupportDist (Fin 2) :=
  ⟨![1 - x, x], by intro θ; fin_cases θ <;> simp <;> linarith, by simp [Fin.sum_univ_two]⟩

theorem P2dist_LRge (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    LRge (P2dist x hx0 hx1) (P2dist y hy0 hy1) ↔ y ≤ x := by
  unfold LRge P2dist
  constructor
  · intro h
    have := h 0 1 (by decide)
    simp at this
    nlinarith
  · intro h θ θ' hθ
    fin_cases θ <;> fin_cases θ' <;> simp at hθ ⊢
    nlinarith

/-- the uninformative signal structure -/
def unif (Θ : Type) [Fintype Θ] [Inhabited Θ] : SignalStructure Θ (Fin 1) :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp, fun _ => ⟨default, one_pos⟩⟩

theorem unif_garbling {Θ : Type} [Fintype Θ] [Inhabited Θ] {S' : Type} [Fintype S']
    (σ' : SignalStructure Θ S') : IsGarbling σ' (unif Θ) (fun _ _ => 1) :=
  ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ => by simp,
    fun s θ => by simp only [unif, one_mul]; rw [σ'.sum_one]⟩

/-- the binary symmetric signal structure `⟨S_λ, π_λ⟩` -/
noncomputable def bin (l : ℝ) (h0 : 0 < l) (h1 : l ≤ 1) : SignalStructure (Fin 2) (Fin 2) :=
  ⟨fun s θ => if s = θ then l else 1 - l,
   fun s θ => by split_ifs <;> linarith,
   fun θ => by fin_cases θ <;> simp [Fin.sum_univ_two],
   fun s => ⟨s, by simp [h0]⟩⟩

theorem bin_MLR (l : ℝ) (h0 : 0 < l) (h1 : l ≤ 1) (h2 : 1 / 2 ≤ l) : IsMLR (bin l h0 h1) := by
  intro s s' θ θ' hs hθ
  fin_cases s <;> fin_cases s' <;> fin_cases θ <;> fin_cases θ' <;> simp [bin] at hs hθ ⊢
  nlinarith

/-- single-task firm -/
def single {Θ : Type} (a : Θ → ℝ) : Firm Θ := ⟨{a}, Finset.singleton_nonempty a⟩

theorem single_slight {Θ : Type} [Fintype Θ] {S S' : Type} [Fintype S] [Fintype S']
    (a : Θ → ℝ) (qI qJ : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S') :
    SlightAtBoth (single a) qI qJ σ σ' := by
  intro gI gJ âI âJ âI' âJ' _ _ hI hI' hJ hJ'
  have e : ∀ {T : Type} [Fintype T] (q : FullSupportDist Θ) (τ : SignalStructure Θ T)
      (b : T → Θ → ℝ), IsSelection (single a) q τ b → ∀ t, b t = a :=
    fun q τ b hb t => Finset.mem_singleton.mp (hb t).1
  exact ⟨fun s s' _ => by rw [e _ _ _ hI, e _ _ _ hI'],
    fun s s' _ => by rw [e _ _ _ hJ, e _ _ _ hJ']⟩

theorem indPay_single {Θ : Type} [Fintype Θ] {S : Type} [Fintype S] (a : Θ → ℝ)
    (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) :
    indPay (single a) q σ s = ∑ θ, posterior q σ s θ * a θ := by
  simp [indPay, single]

end StatDiscrimInfo

namespace StatDiscrimInfo

theorem aux_case_i :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        ¬ A.IsMonotone ∧ IsMLR σ' ∧ LRge qI p ∧ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ' := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, single ![1, 0],
    P2dist (1/2) (by norm_num) (by norm_num), P2dist (3/4) (by norm_num) (by norm_num),
    P2dist (1/4) (by norm_num) (by norm_num), Fin 1, Fin 2, inferInstance, inferInstance,
    inferInstance, unif (Fin 2), bin 1 one_pos le_rfl, ?_, ⟨_, unif_garbling _⟩, ?_,
    bin_MLR 1 one_pos le_rfl (by norm_num), ?_, ?_, single_slight _ _ _ _ _, ?_⟩
  · rw [P2dist_LRge]; norm_num
  · intro h
    have := h _ (Finset.mem_singleton_self _) (show (0 : Fin 2) < 1 by decide)
    simp at this; linarith
  · rw [P2dist_LRge]; norm_num
  · rw [P2dist_LRge]; norm_num
  · unfold NarrowsGap avgPay
    simp only [indPay_single]
    simp [posterior, Fin.sum_univ_two, P2dist, unif, bin]
    norm_num

end StatDiscrimInfo

namespace StatDiscrimInfo

theorem mono01 : (single (![0, 1] : Fin 2 → ℝ)).IsMonotone := by
  intro b hb; rw [Finset.mem_singleton.mp hb]
  intro x y h; fin_cases x <;> fin_cases y <;> simp at h ⊢

theorem aux_case_iii :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ IsMLR σ' ∧ ¬ LRge qI p ∧ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ' := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, single ![0, 1],
    P2dist (3/4) (by norm_num) (by norm_num), P2dist (1/4) (by norm_num) (by norm_num),
    P2dist (1/6) (by norm_num) (by norm_num), Fin 1, Fin 2, inferInstance, inferInstance,
    inferInstance, unif (Fin 2), bin (3/4) (by norm_num) (by norm_num), ?_, ⟨_, unif_garbling _⟩,
    mono01, bin_MLR _ _ _ (by norm_num), ?_, ?_, single_slight _ _ _ _ _, ?_⟩
  · rw [P2dist_LRge]; norm_num
  · rw [P2dist_LRge]; norm_num
  · rw [P2dist_LRge]; norm_num
  · unfold NarrowsGap avgPay
    simp only [indPay_single]
    simp [posterior, Fin.sum_univ_two, P2dist, unif, bin]
    norm_num

theorem aux_case_iv :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ IsMLR σ' ∧ LRge qI p ∧ ¬ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ' := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, single ![0, 1],
    P2dist (1/4) (by norm_num) (by norm_num), P2dist (5/6) (by norm_num) (by norm_num),
    P2dist (3/4) (by norm_num) (by norm_num), Fin 1, Fin 2, inferInstance, inferInstance,
    inferInstance, unif (Fin 2), bin (3/4) (by norm_num) (by norm_num), ?_, ⟨_, unif_garbling _⟩,
    mono01, bin_MLR _ _ _ (by norm_num), ?_, ?_, single_slight _ _ _ _ _, ?_⟩
  · rw [P2dist_LRge]; norm_num
  · rw [P2dist_LRge]; norm_num
  · rw [P2dist_LRge]; norm_num
  · unfold NarrowsGap avgPay
    simp only [indPay_single]
    simp [posterior, Fin.sum_univ_two, P2dist, unif, bin]
    norm_num

/-- distribution on `Fin 3` -/
noncomputable def P3dist (x0 x1 x2 : ℝ) (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2)
    (hs : x0 + x1 + x2 = 1) : FullSupportDist (Fin 3) :=
  ⟨![x0, x1, x2], by intro θ; fin_cases θ <;> simp [h0, h1, h2], by simp [Fin.sum_univ_three, hs]⟩

/-- Example 4: reveals whether the type is `1`. -/
def sig4 : SignalStructure (Fin 3) (Fin 2) :=
  ⟨![![1, 0, 1], ![0, 1, 0]],
   fun s θ => by fin_cases s <;> fin_cases θ <;> simp,
   fun θ => by fin_cases θ <;> simp [Fin.sum_univ_two],
   fun s => by fin_cases s; exacts [⟨0, by simp⟩, ⟨1, by simp⟩]⟩

theorem aux_case_ii :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ ¬ IsMLR σ' ∧ LRge qI p ∧ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ' := by
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, single ![0, 1, 2],
    P3dist (7/40) (11/40) (22/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    P3dist (4/40) (12/40) (24/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    P3dist (10/40) (10/40) (20/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Fin 1, Fin 2, inferInstance, inferInstance,
    inferInstance, unif (Fin 3), sig4, ?_, ⟨_, unif_garbling _⟩, ?_, ?_, ?_, ?_,
    single_slight _ _ _ _ _, ?_⟩
  · intro θ θ' h; fin_cases θ <;> fin_cases θ' <;> simp [P3dist] at h ⊢ <;> norm_num
  · intro b hb; rw [Finset.mem_singleton.mp hb]
    intro x y h; fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> norm_num
  · intro h
    have := h 0 1 1 2 (by decide) (by decide)
    simp [sig4] at this; linarith
  · intro θ θ' h; fin_cases θ <;> fin_cases θ' <;> simp [P3dist] at h ⊢ <;> norm_num
  · intro θ θ' h; fin_cases θ <;> fin_cases θ' <;> simp [P3dist] at h ⊢ <;> norm_num
  · unfold NarrowsGap avgPay
    simp only [indPay_single]
    simp [posterior, Fin.sum_univ_two, Fin.sum_univ_three, P3dist, unif, sig4]
    norm_num

end StatDiscrimInfo

namespace StatDiscrimInfo

/-- the two-task firm `{a, ã}` with `a(θ) = θ`, `ã(θ) = 4(2θ − 1)` -/
noncomputable def firm5 : Firm (Fin 2) :=
  ⟨{![0, 1], ![-4, 4]}, Finset.insert_nonempty _ _⟩

theorem firm5_mono : firm5.IsMonotone := by
  intro b hb
  simp only [firm5, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;>
  · intro x y h; fin_cases x <;> fin_cases y <;> simp at h ⊢

theorem indPay_firm5 {S : Type} [Fintype S] (q : FullSupportDist (Fin 2))
    (σ : SignalStructure (Fin 2) S) (s : S) :
    indPay firm5 q σ s = max (∑ θ, posterior q σ s θ * (![0, 1] : Fin 2 → ℝ) θ)
      (∑ θ, posterior q σ s θ * (![-4, 4] : Fin 2 → ℝ) θ) := by
  simp [indPay, firm5, Finset.sup'_insert]

noncomputable def garb5 : Fin 2 → Fin 2 → ℝ := fun s s' => if s = s' then 32/39 else 7/39

theorem aux_case_v :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ IsMLR σ' ∧ LRge qI p ∧ LRge p qJ ∧ NotSlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ' := by
  have hIJ : LRge (P2dist (3/4) (by norm_num) (by norm_num))
      (P2dist (1/4) (by norm_num) (by norm_num)) := by rw [P2dist_LRge]; norm_num
  have hIp : LRge (P2dist (3/4) (by norm_num) (by norm_num))
      (P2dist (1/2) (by norm_num) (by norm_num)) := by rw [P2dist_LRge]; norm_num
  have hpJ : LRge (P2dist (1/2) (by norm_num) (by norm_num))
      (P2dist (1/4) (by norm_num) (by norm_num)) := by rw [P2dist_LRge]; norm_num
  have hMLR : IsMLR (bin (4/5) (by norm_num) (by norm_num)) := bin_MLR _ _ _ (by norm_num)
  have hG : IsGarbling (bin (4/5) (by norm_num) (by norm_num)) (bin (9/13) (by norm_num) (by norm_num))
      garb5 := by
    refine ⟨fun s s' => ?_, fun s' => ?_, fun s θ => ?_⟩
    · unfold garb5; split_ifs <;> norm_num
    · fin_cases s' <;> simp [garb5, Fin.sum_univ_two] <;> norm_num
    · fin_cases s <;> fin_cases θ <;> simp [garb5, bin, Fin.sum_univ_two] <;> norm_num
  have hnot : ¬ NarrowsGap firm5 (P2dist (1/2) (by norm_num) (by norm_num))
      (P2dist (3/4) (by norm_num) (by norm_num)) (P2dist (1/4) (by norm_num) (by norm_num))
      (bin (9/13) (by norm_num) (by norm_num)) (bin (4/5) (by norm_num) (by norm_num)) := by
    unfold NarrowsGap avgPay
    simp only [indPay_firm5]
    simp [posterior, Fin.sum_univ_two, P2dist, bin]
    norm_num [max_def]
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, firm5, _, _, _, Fin 2, Fin 2,
    inferInstance, inferInstance, inferInstance, _, _, hIJ, ⟨_, hG⟩, firm5_mono, hMLR, hIp, hpJ,
    ?_, hnot⟩
  intro gI gJ âI âJ âI' âJ' hgI hgJ hâI hâI' hâJ hâJ' hsl
  exact hnot (proposition_1 firm5 _ _ _ _ _ hIJ gI gJ hgI hgJ âI âJ âI' âJ' hâI hâI' hâJ hâJ'
    firm5_mono hMLR hIp hpJ hsl)

end StatDiscrimInfo

namespace StatDiscrimInfo

end StatDiscrimInfo

open StatDiscrimInfo in
theorem solution :
    -- (i) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        ¬ A.IsMonotone ∧ IsMLR σ' ∧ LRge qI p ∧ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') ∧
    -- (ii) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ ¬ IsMLR σ' ∧ LRge qI p ∧ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') ∧
    -- (iii) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ IsMLR σ' ∧ ¬ LRge qI p ∧ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') ∧
    -- (iv) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ IsMLR σ' ∧ LRge qI p ∧ ¬ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') ∧
    -- (v) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ IsMLR σ' ∧ LRge qI p ∧ LRge p qJ ∧ NotSlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') :=
  ⟨aux_case_i, aux_case_ii, aux_case_iii, aux_case_iv, aux_case_v⟩


