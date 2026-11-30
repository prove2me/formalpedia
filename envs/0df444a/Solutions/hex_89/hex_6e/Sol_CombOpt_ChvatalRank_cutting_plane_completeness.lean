-- Prove2me | solution 1 for CombOpt.ChvatalRank.cutting_plane_completeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:14:05.953869+00:00
-- url     : https://prove2.me/submissions/6204847a-4331-4c35-b89e-ad38da7a91fc

import Mathlib
import Definitions.hex_97.hex_3c.Def_RobustToDynamics_polyhedron
import Definitions.hex_7c.hex_18.Def_CombOpt_ChvatalRank_IsCuttingPlaneProof
import Definitions.hex_ed.hex_e6.Def_CombOpt_ChvatalRank_IsRationalPolytope
import Definitions.hex_d9.hex_a0.Def_CombOpt_ChvatalRank_IsGomoryChvatalCut
import Theorems.hex_45.hex_4f.Thm_LinearOptimization_farkas_inequality_form
import Theorems.hex_84.hex_e2.Thm_SteinitzExchange_Duality_farkas_affine_form1

open Matrix
namespace CombOpt.ChvatalRank

section CPReachSec
variable {n : ℕ}

lemma cp_cont_dot (c : Fin n → ℝ) : Continuous (fun x : Fin n → ℝ => c ⬝ᵥ x) :=
  continuous_const.dotProduct continuous_id

def CPReach (S T : Set (Fin n → ℝ)) : Prop :=
  ∀ R : Set (Fin n → ℝ) → Prop, R S →
    (∀ U c t, R U → IsGomoryChvatalCut U c t → R (U ∩ {x | c ⬝ᵥ x ≤ t})) → R T

lemma cp_reach_refl (S : Set (Fin n → ℝ)) : CPReach S S := fun _ h0 _ => h0

lemma cp_reach_step {S T : Set (Fin n → ℝ)} (h : CPReach S T) {c : Fin n → ℝ} {t : ℝ}
    (hc : IsGomoryChvatalCut T c t) : CPReach S (T ∩ {x | c ⬝ᵥ x ≤ t}) :=
  fun R h0 hs => hs _ c t (h R h0 hs) hc

lemma cp_reach_trans {S T U : Set (Fin n → ℝ)} (h1 : CPReach S T) (h2 : CPReach T U) :
    CPReach S U :=
  h2 (CPReach S) h1 (fun _ _ _ hU hc => cp_reach_step hU hc)

lemma cp_reach_subset {S T : Set (Fin n → ℝ)} (h : CPReach S T) : T ⊆ S :=
  h (fun U => U ⊆ S) le_rfl (fun _ _ _ hU _ => Set.inter_subset_left.trans hU)

lemma cp_reach_compact {S T : Set (Fin n → ℝ)} (hS : IsCompact S) (h : CPReach S T) :
    IsCompact T :=
  h IsCompact hS (fun _ c _ hU _ => hU.inter_right (isClosed_le (cp_cont_dot c) continuous_const))

lemma cp_reach_eq {S T T' : Set (Fin n → ℝ)} (h : CPReach S T) (e : T = T') : CPReach S T' :=
  e ▸ h

lemma cp_lambda {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w c : Fin n → ℝ} {l d d'' : ℝ}
    (hSl : ∀ y ∈ S, w ⬝ᵥ y ≤ l) (hd : ∀ y ∈ S, w ⬝ᵥ y = l → c ⬝ᵥ y ≤ d) (hdd : d < d'') :
    ∃ lam : ℕ, ∀ y ∈ S, c ⬝ᵥ y + lam * (w ⬝ᵥ y) ≤ d'' + lam * l := by
  set K := S ∩ {y | d'' ≤ c ⬝ᵥ y} with hKdef
  have hK : IsCompact K := hS.inter_right (isClosed_le continuous_const (cp_cont_dot c))
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨0, fun y hy => ?_⟩
    have hyK : y ∉ K := by rw [hKe]; exact fun h => h
    have : ¬ d'' ≤ c ⬝ᵥ y := fun h => hyK ⟨hy, h⟩
    push_cast; linarith
  · obtain ⟨y0, hy0K, hy0min⟩ := hK.exists_isMinOn hKne
      (f := fun y => l - w ⬝ᵥ y) (continuous_const.sub (cp_cont_dot w)).continuousOn
    obtain ⟨y1, hy1K, hy1max⟩ := hK.exists_isMaxOn hKne (cp_cont_dot c).continuousOn
    have hμ : 0 < l - w ⬝ᵥ y0 := by
      have h1 := hSl y0 hy0K.1
      rcases lt_or_eq_of_le h1 with h | h
      · linarith
      · exfalso
        have h3 := hd y0 hy0K.1 h
        have h4 := hy0K.2
        simp only [Set.mem_ofPred_eq] at h4
        linarith
    obtain ⟨lam, hlam⟩ := exists_nat_ge ((c ⬝ᵥ y1 - d'') / (l - w ⬝ᵥ y0))
    refine ⟨lam, fun y hy => ?_⟩
    by_cases hyK : d'' ≤ c ⬝ᵥ y
    · have h1 : l - w ⬝ᵥ y0 ≤ l - w ⬝ᵥ y := hy0min ⟨hy, hyK⟩
      have h2 : c ⬝ᵥ y ≤ c ⬝ᵥ y1 := hy1max ⟨hy, hyK⟩
      have h3 : c ⬝ᵥ y1 - d'' ≤ lam * (l - w ⬝ᵥ y0) := by rwa [div_le_iff₀ hμ] at hlam
      have h4 : (lam : ℝ) * (l - w ⬝ᵥ y0) ≤ lam * (l - w ⬝ᵥ y) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      nlinarith
    · push Not at hyK
      have h5 := hSl y hy
      have : (0 : ℝ) ≤ lam * (l - w ⬝ᵥ y) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith

lemma cp_rotation {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w : Fin n → ℝ}
    (hw : IsIntegralVector w) {l : ℤ} (hSl : ∀ x ∈ S, w ⬝ᵥ x ≤ l) {G : Set (Fin n → ℝ)}
    (hG : CPReach (S ∩ {x | w ⬝ᵥ x = l}) G) :
    ∃ T, CPReach S T ∧ T ∩ {x | w ⬝ᵥ x = l} ⊆ G := by
  refine hG (fun G => ∃ T, CPReach S T ∧ T ∩ {x | w ⬝ᵥ x = l} ⊆ G)
    ⟨S, cp_reach_refl S, le_rfl⟩ ?_
  rintro U c t ⟨T, hT, hTU⟩ ⟨hc, d, hd, rfl⟩
  have hTc := cp_reach_compact hS hT
  have hTS := cp_reach_subset hT
  set d'' : ℝ := (d + ⌊d⌋ + 1) / 2 with hd''
  have hfl1 := Int.floor_le d
  have hfl2 := Int.lt_floor_add_one d
  have hfl : ⌊d''⌋ = ⌊d⌋ := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have hdd : d < d'' := by linarith
  obtain ⟨lam, hlam⟩ := cp_lambda hTc (fun y hy => hSl y (hTS hy))
    (fun y hy hyl => hd y (hTU ⟨hy, hyl⟩)) hdd
  have hcast : (lam : ℝ) * (l : ℝ) = ((lam * l : ℤ) : ℝ) := by push_cast; ring
  have hcut : IsGomoryChvatalCut T (c + (lam : ℝ) • w) ((⌊d''⌋ + lam * l : ℤ) : ℝ) := by
    refine ⟨?_, d'' + lam * l, fun y hy => ?_, ?_⟩
    · intro i
      obtain ⟨a, ha⟩ := hc i
      obtain ⟨b, hb⟩ := hw i
      exact ⟨a + lam * b, by simp [ha, hb]⟩
    · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; exact hlam y hy
    · rw [hcast, Int.floor_add_intCast]
  refine ⟨_, cp_reach_step hT hcut, ?_⟩
  rintro x ⟨⟨hxT, hx⟩, hxl⟩
  refine ⟨hTU ⟨hxT, hxl⟩, ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hxl ⊢
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hxl, hfl] at hx
  push_cast at hx
  linarith

lemma cp_descent_step {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w : Fin n → ℝ}
    (hw : IsIntegralVector w) {l : ℤ} (hSl : ∀ x ∈ S, w ⬝ᵥ x ≤ l)
    (h0 : CPReach (S ∩ {x | w ⬝ᵥ x = l}) ∅) :
    ∃ T, CPReach S T ∧ ∀ x ∈ T, w ⬝ᵥ x ≤ (l : ℝ) - 1 := by
  obtain ⟨T1, hT1, hT1e⟩ := cp_rotation hS hw hSl h0
  have hT1c := cp_reach_compact hS hT1
  have hlt : ∀ x ∈ T1, w ⬝ᵥ x < l := by
    intro x hx
    rcases lt_or_eq_of_le (hSl x (cp_reach_subset hT1 hx)) with h | h
    · exact h
    · exact (hT1e ⟨hx, h⟩).elim
  obtain ⟨d, hdl, hd⟩ : ∃ d : ℝ, d < l ∧ ∀ x ∈ T1, w ⬝ᵥ x ≤ d := by
    rcases T1.eq_empty_or_nonempty with he | hne
    · exact ⟨l - 1, by linarith, by simp [he]⟩
    · obtain ⟨y, hy, hymax⟩ := hT1c.exists_isMaxOn hne (cp_cont_dot w).continuousOn
      exact ⟨w ⬝ᵥ y, hlt y hy, fun x hx => hymax hx⟩
  refine ⟨_, cp_reach_step hT1 (c := w) (t := ((⌊d⌋ : ℤ) : ℝ)) ⟨hw, d, hd, rfl⟩,
    fun x hx => ?_⟩
  have h1 : w ⬝ᵥ x ≤ ⌊d⌋ := hx.2
  have h2 : ⌊d⌋ < l := Int.floor_lt.mpr hdl
  have h3 : ⌊d⌋ ≤ l - 1 := by omega
  have h4 : ((⌊d⌋ : ℤ) : ℝ) ≤ ((l - 1 : ℤ) : ℝ) := by exact_mod_cast h3
  push_cast at h4
  linarith

lemma cp_descent {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w : Fin n → ℝ}
    (hw : IsIntegralVector w) {l0 l1 : ℤ} (hS0 : ∀ x ∈ S, w ⬝ᵥ x ≤ l0)
    (H : ∀ (T : Set (Fin n → ℝ)) (l : ℤ), l1 < l → T ⊆ S → IsCompact T →
      (∀ x ∈ T, w ⬝ᵥ x = l) → CPReach T ∅) :
    ∃ T, CPReach S T ∧ ∀ x ∈ T, w ⬝ᵥ x ≤ l1 := by
  have key : ∀ m : ℕ, ∃ T, CPReach S T ∧
      ∀ x ∈ T, w ⬝ᵥ x ≤ ((max (l0 - m) l1 : ℤ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨S, cp_reach_refl S, fun x hx => (hS0 x hx).trans ?_⟩
      exact_mod_cast (show l0 ≤ max (l0 - ((0 : ℕ) : ℤ)) l1 by simp)
    | succ m ih =>
      obtain ⟨T, hT, hk⟩ := ih
      by_cases hle : l0 - m ≤ l1
      · refine ⟨T, hT, fun x hx => (hk x hx).trans ?_⟩
        exact_mod_cast (show max (l0 - (m : ℤ)) l1 ≤ max (l0 - ((m + 1 : ℕ) : ℤ)) l1 by
          rw [max_eq_right hle]; exact le_max_right _ _)
      · push Not at hle
        set l : ℤ := l0 - m with hl
        have hmax1 : max (l0 - (m : ℤ)) l1 = l := max_eq_left hle.le
        have hmax2 : max (l0 - ((m + 1 : ℕ) : ℤ)) l1 = l - 1 := by
          push_cast; rw [max_eq_left (by omega)]; ring
        have hTc : IsCompact T := cp_reach_compact hS hT
        have hTl : ∀ x ∈ T, w ⬝ᵥ x ≤ l := fun x hx => by
          have := hk x hx; rwa [hmax1] at this
        have h0 := H (T ∩ {x | w ⬝ᵥ x = l}) l hle
          (fun x hx => cp_reach_subset hT hx.1)
          (hTc.inter_right (isClosed_eq (cp_cont_dot w) continuous_const))
          (fun x hx => hx.2)
        obtain ⟨T', hT', hT'l⟩ := cp_descent_step hTc hw hTl h0
        refine ⟨T', cp_reach_trans hT hT', fun x hx => ?_⟩
        have := hT'l x hx
        rw [hmax2]; push_cast; linarith
  obtain ⟨T, hT, hk⟩ := key (l0 - l1).toNat
  refine ⟨T, hT, fun x hx => (hk x hx).trans ?_⟩
  have : max (l0 - (((l0 - l1).toNat : ℕ) : ℤ)) l1 = l1 := by
    apply max_eq_right; omega
  rw [this]

noncomputable def cpCoords (S : Set (Fin n → ℝ)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i)

lemma cp_mem_cpCoords {S : Set (Fin n → ℝ)} {i : Fin n} :
    i ∈ cpCoords S ↔ ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i := by
  classical
  unfold cpCoords
  simp

lemma cp_single_dot (i : Fin n) (x : Fin n → ℝ) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ x = x i := by
  simp [single_dotProduct]

lemma cp_single_integral (i : Fin n) : IsIntegralVector (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
  intro j
  by_cases h : j = i
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [h]⟩

lemma cp_lemmaE : ∀ (N : ℕ) (S : Set (Fin n → ℝ)), (cpCoords S).card ≤ N → IsCompact S →
    (∀ x ∈ S, ¬ IsIntegralVector x) → CPReach S ∅ := by
  intro N
  induction N with
  | zero =>
    intro S hN hS hno
    rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · exact cp_reach_eq (cp_reach_refl S) he
    · have hcard : cpCoords S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hN)
      have hsub : ∀ x ∈ S, x = v := by
        intro x hx
        funext i
        by_contra hne
        have : i ∈ cpCoords S := cp_mem_cpCoords.mpr ⟨x, hx, v, hv, hne⟩
        rw [hcard] at this
        exact absurd this (Finset.notMem_empty i)
      have hv' := hno v hv
      simp only [IsIntegralVector, not_forall] at hv'
      obtain ⟨i, hi⟩ := hv'
      have hcut : IsGomoryChvatalCut S (Pi.single i 1) ((⌊v i⌋ : ℤ) : ℝ) :=
        ⟨cp_single_integral i, v i, fun y hy => by rw [hsub y hy, cp_single_dot], rfl⟩
      refine cp_reach_eq (cp_reach_step (cp_reach_refl S) hcut) ?_
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx h1
      rw [hsub x hx, cp_single_dot] at h1
      exact hi ⟨⌊v i⌋, le_antisymm h1 (Int.floor_le _)⟩
  | succ N ih =>
    intro S hN hS hno
    by_cases h0 : (cpCoords S).card ≤ N
    · exact ih S h0 hS hno
    · have hpos : 0 < (cpCoords S).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      rcases S.eq_empty_or_nonempty with he | hne
      · exact cp_reach_eq (cp_reach_refl S) he
      have hcont : Continuous (fun x : Fin n → ℝ => x i) := continuous_apply i
      obtain ⟨xu, hxu, hmax⟩ := hS.exists_isMaxOn hne hcont.continuousOn
      obtain ⟨xl, hxl, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
      obtain ⟨T, hT, hk⟩ := cp_descent hS (cp_single_integral i) (l0 := ⌈xu i⌉)
        (l1 := ⌈xl i⌉ - 1)
        (fun x hx => by
          rw [cp_single_dot]; exact (show x i ≤ xu i from hmax hx).trans (Int.le_ceil _))
        (by
          intro T l _ hTS hT hTl
          apply ih T _ hT (fun x hx => hno x (hTS hx))
          have hsub : cpCoords T ⊆ (cpCoords S).erase i := by
            intro j hj
            obtain ⟨x, hx, y, hy, hxy⟩ := cp_mem_cpCoords.mp hj
            refine Finset.mem_erase.mpr ⟨?_, cp_mem_cpCoords.mpr ⟨x, hTS hx, y, hTS hy, hxy⟩⟩
            rintro rfl
            have h1 := hTl x hx
            have h2 := hTl y hy
            rw [cp_single_dot] at h1 h2
            exact hxy (h1.trans h2.symm)
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi] at this
          omega)
      refine cp_reach_eq hT ?_
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 := hk x hx
      have h2 : xl i ≤ x i := hmin (cp_reach_subset hT hx)
      rw [cp_single_dot] at h1
      have h3 := Int.ceil_lt_add_one (xl i)
      push_cast at h1
      linarith

lemma cp_lemmaW {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w : Fin n → ℝ}
    (hw : IsIntegralVector w) {t : ℝ} (hval : ∀ z ∈ S, IsIntegralVector z → w ⬝ᵥ z ≤ t) :
    ∃ T, CPReach S T ∧ ∀ x ∈ T, w ⬝ᵥ x ≤ t := by
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨S, cp_reach_refl S, fun x hx => ?_⟩
    rw [he] at hx; exact hx.elim
  obtain ⟨xu, hxu, hmax⟩ := hS.exists_isMaxOn hne (cp_cont_dot w).continuousOn
  obtain ⟨T, hT, hk⟩ := cp_descent hS hw (l0 := ⌈w ⬝ᵥ xu⌉) (l1 := ⌊t⌋)
    (fun x hx => (show w ⬝ᵥ x ≤ w ⬝ᵥ xu from hmax hx).trans (Int.le_ceil _))
    (by
      intro T l hl hTS hT hTl
      apply cp_lemmaE _ T le_rfl hT
      intro x hx hxi
      have h1 := hval x (hTS hx) hxi
      rw [hTl x hx] at h1
      have h2 : t < l := Int.floor_lt.mp hl
      linarith)
  exact ⟨T, hT, fun x hx => (hk x hx).trans (Int.floor_le t)⟩

def cpState {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : ℕ)
    (sA : ℕ → Fin n → ℝ) (sB : ℕ → ℝ) (Y : ℕ → ℕ → ℝ) : Prop :=
  (∀ i : Fin m, sA i = A i ∧ sB i = b i) ∧
  ∀ k < M, IsDerivedCut (fun j : Fin (m + k) => sA j) (fun j : Fin (m + k) => sB j)
    (fun j : Fin (m + k) => Y k j) (sA (m + k)) (sB (m + k))

def cpPoly (m M : ℕ) (sA : ℕ → Fin n → ℝ) (sB : ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ j < m + M, sA j ⬝ᵥ x ≤ sB j}

lemma cp_state_init {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃ sA sB Y, cpState A b 0 sA sB Y ∧ cpPoly m 0 sA sB = RobustToDynamics.polyhedron A b := by
  refine ⟨fun j => if h : j < m then A ⟨j, h⟩ else 0, fun j => if h : j < m then b ⟨j, h⟩ else 0,
    fun _ _ => 0, ⟨fun i => by simp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩, ?_⟩
  ext x
  simp only [cpPoly, RobustToDynamics.polyhedron, Set.mem_ofPred_eq, add_zero]
  constructor
  · intro h i
    have := h i i.2
    rw [dif_pos i.2, dif_pos i.2] at this
    exact this
  · intro h j hj
    rw [dif_pos hj, dif_pos hj]
    exact h ⟨j, hj⟩

lemma cp_state_extend {m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {M : ℕ}
    {sA : ℕ → Fin n → ℝ} {sB : ℕ → ℝ} {Y : ℕ → ℕ → ℝ} (hs : cpState A b M sA sB Y)
    {z : Fin (m + M) → ℝ} {c : Fin n → ℝ} {t : ℝ}
    (hd : IsDerivedCut (fun j : Fin (m + M) => sA j) (fun j : Fin (m + M) => sB j) z c t) :
    cpState A b (M + 1) (Function.update sA (m + M) c) (Function.update sB (m + M) t)
      (Function.update Y M (fun j => if h : j < m + M then z ⟨j, h⟩ else 0)) ∧
    cpPoly m (M + 1) (Function.update sA (m + M) c) (Function.update sB (m + M) t) =
      cpPoly m M sA sB ∩ {x | c ⬝ᵥ x ≤ t} := by
  obtain ⟨hs1, hs2⟩ := hs
  have hM : IsDerivedCut (fun j : Fin (m + M) => Function.update sA (m + M) c j)
      (fun j : Fin (m + M) => Function.update sB (m + M) t j)
      (fun j : Fin (m + M) =>
        Function.update Y M (fun j => if h : j < m + M then z ⟨j, h⟩ else 0) M j)
      (Function.update sA (m + M) c (m + M)) (Function.update sB (m + M) t (m + M)) := by
    have e1 : (fun j : Fin (m + M) => Function.update sA (m + M) c j) = fun j : Fin (m + M) => sA j := by
      funext j; exact Function.update_of_ne (by have := j.isLt; omega) _ _
    have e2 : (fun j : Fin (m + M) => Function.update sB (m + M) t j) = fun j : Fin (m + M) => sB j := by
      funext j; exact Function.update_of_ne (by have := j.isLt; omega) _ _
    have e3 : (fun j : Fin (m + M) =>
        Function.update Y M (fun j => if h : j < m + M then z ⟨j, h⟩ else 0) M j) = z := by
      funext j; rw [Function.update_self]; simp [j.isLt]
    rw [e1, e2, e3, Function.update_self, Function.update_self]; exact hd
  refine ⟨⟨fun i => ?_, fun k hk => ?_⟩, ?_⟩
  · have : (i : ℕ) ≠ m + M := by have := i.isLt; omega
    rw [Function.update_of_ne this, Function.update_of_ne this]
    exact hs1 i
  · by_cases hkM : k = M
    · exact hkM ▸ hM
    · have hk' : k < M := by omega
      have hne : m + k ≠ m + M := by omega
      have e1 : (fun j : Fin (m + k) => Function.update sA (m + M) c j) = fun j : Fin (m + k) => sA j := by
        funext j; exact Function.update_of_ne (by have := j.isLt; omega) _ _
      have e2 : (fun j : Fin (m + k) => Function.update sB (m + M) t j) = fun j : Fin (m + k) => sB j := by
        funext j; exact Function.update_of_ne (by have := j.isLt; omega) _ _
      rw [e1, e2, Function.update_of_ne hne, Function.update_of_ne hne,
        Function.update_of_ne hkM]
      exact hs2 k hk'
  · ext x
    simp only [cpPoly, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have := h j (by omega)
        rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at this
      · have := h (m + M) (by omega)
        rwa [Function.update_self, Function.update_self] at this
    · rintro ⟨h, hc⟩ j hj
      by_cases hjM : j = m + M
      · subst hjM; rw [Function.update_self, Function.update_self]; exact hc
      · rw [Function.update_of_ne hjM, Function.update_of_ne hjM]; exact h j (by omega)

lemma cp_state_farkas {m : ℕ} {M : ℕ}
    {sA : ℕ → Fin n → ℝ} {sB : ℕ → ℝ}
    (hne : (cpPoly m M sA sB).Nonempty) {c : Fin n → ℝ} (hc : IsIntegralVector c) {d : ℝ}
    (hd : ∀ x ∈ cpPoly m M sA sB, c ⬝ᵥ x ≤ d) :
    ∃ (z : Fin (m + M) → ℝ) (t : ℝ), t ≤ ((⌊d⌋ : ℤ) : ℝ) ∧
      IsDerivedCut (fun j : Fin (m + M) => sA j) (fun j : Fin (m + M) => sB j) z c t := by
  set B : Matrix (Fin (m + M)) (Fin n) ℝ := Matrix.of (fun j k => sA j k) with hB
  set β : Fin (m + M) → ℝ := fun j => sB j with hβ
  have hmem : ∀ x, x ∈ cpPoly m M sA sB ↔ B *ᵥ x ≤ β := by
    intro x; constructor
    · intro h j; exact h j j.isLt
    · intro h j hj; exact h ⟨j, hj⟩
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨p, hp, hpc, hpb⟩ :=
    (LinearOptimization.farkas_inequality_form B β c d ⟨x0, (hmem x0).mp hx0⟩).mp
      (fun x hx => hd x ((hmem x).mpr hx))
  refine ⟨p, ⌊∑ j, p j * β j⌋, ?_, ⟨fun j => hp j, ?_, hc, rfl⟩⟩
  · have : ∑ j, p j * β j ≤ d := hpb
    exact_mod_cast Int.floor_mono this
  · rw [← hpc]; funext k
    simp [hB, mulVec, dotProduct, transpose_apply, of_apply, mul_comm]

lemma cp_sum_ext {m M : ℕ} {R : Type*} [AddCommMonoid R] (F : Fin (m + M) → R) (G : Fin m → R)
    (hF : ∀ j : Fin (m + M), ∀ h : (j : ℕ) < m, F j = G ⟨j, h⟩)
    (hF0 : ∀ j : Fin (m + M), ¬ (j : ℕ) < m → F j = 0) :
    ∑ j, F j = ∑ i, G i := by
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin m, F (Fin.castAdd M i) = G i := fun i => by
    rw [hF _ (by simp)]; rfl
  have h2 : ∀ i : Fin M, F (Fin.natAdd m i) = 0 := fun i => hF0 _ (by simp)
  simp [h1, h2]

lemma cp_state_empty {m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {M : ℕ}
    {sA : ℕ → Fin n → ℝ} {sB : ℕ → ℝ} {Y : ℕ → ℕ → ℝ} (hs : cpState A b M sA sB Y)
    (he : cpPoly m M sA sB = ∅) {w : Fin n → ℝ} (hw : IsIntegralVector w) {y0 : Fin m → ℝ}
    (hy0 : 0 ≤ y0) (hy0w : y0 ᵥ* A = w) (t : ℝ) :
    ∃ (z : Fin (m + M) → ℝ) (t' : ℝ), t' ≤ t ∧
      IsDerivedCut (fun j : Fin (m + M) => sA j) (fun j : Fin (m + M) => sB j) z w t' := by
  rcases SteinitzExchange.Duality.farkas_affine_form1 (fun j : Fin (m + M) => sA j)
      (fun j => sB j) with ⟨x, hx⟩ | ⟨y, hy, _, hya, hyb⟩
  · exfalso
    have : x ∈ cpPoly m M sA sB := fun j hj => hx ⟨j, hj⟩
    rw [he] at this; exact this
  set s : ℝ := -(∑ j, y j * sB j) with hs_def
  have hspos : 0 < s := by linarith
  set e : Fin (m + M) → ℝ := fun j => if h : (j : ℕ) < m then y0 ⟨j, h⟩ else 0 with he_def
  set μ : ℝ := max 0 ((∑ i, y0 i * b i - t) / s) with hμ
  have hμ0 : 0 ≤ μ := le_max_left _ _
  have hμ1 : ∑ i, y0 i * b i - t ≤ μ * s := by
    have := le_max_right 0 ((∑ i, y0 i * b i - t) / s)
    rw [← hμ, div_le_iff₀ hspos] at this; exact this
  have hsA : ∀ k : Fin n, ∑ j, e j * sA j k = w k := by
    intro k
    rw [cp_sum_ext (fun j => e j * sA j k) (fun i => y0 i * A i k)]
    · rw [← hy0w]; simp [vecMul, dotProduct]
    · intro j h; simp only [he_def, dif_pos h]; rw [(hs.1 ⟨j, h⟩).1]
    · intro j h; simp [he_def, h]
  have hsB : ∑ j, e j * sB j = ∑ i, y0 i * b i := by
    rw [cp_sum_ext (fun j => e j * sB j) (fun i => y0 i * b i)]
    · intro j h; simp only [he_def, dif_pos h]; rw [(hs.1 ⟨j, h⟩).2]
    · intro j h; simp [he_def, h]
  refine ⟨fun j => e j + μ * y j, ⌊∑ j, (e j + μ * y j) * sB j⌋, ?_, ⟨fun j => ?_, ?_, hw, rfl⟩⟩
  · have hval : ∑ j, (e j + μ * y j) * sB j = ∑ i, y0 i * b i - μ * s := by
      simp only [add_mul, Finset.sum_add_distrib, hsB, hs_def, mul_assoc, ← Finset.mul_sum]
      ring
    have := Int.floor_le (∑ j, (e j + μ * y j) * sB j)
    linarith
  · have h1 : 0 ≤ e j := by
      simp only [he_def]; split_ifs
      · exact hy0 _
      · exact le_rfl
    exact add_nonneg h1 (mul_nonneg hμ0 (hy j))
  · funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [hsA k]
    have : ∑ j, μ * y j * sA j k = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum, hya k, mul_zero]
    rw [this, add_zero]

lemma cp_reach_to_state {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {T : Set (Fin n → ℝ)} (hT : CPReach (RobustToDynamics.polyhedron A b) T) :
    ∃ M sA sB Y, cpState A b M sA sB Y ∧ cpPoly m M sA sB ⊆ T := by
  refine hT (fun T => ∃ M sA sB Y, cpState A b M sA sB Y ∧ cpPoly m M sA sB ⊆ T) ?_ ?_
  · obtain ⟨sA, sB, Y, hs, he⟩ := cp_state_init A b
    exact ⟨0, sA, sB, Y, hs, he.le⟩
  · rintro U c t ⟨M, sA, sB, Y, hs, hsub⟩ ⟨hc, d, hd, rfl⟩
    rcases (cpPoly m M sA sB).eq_empty_or_nonempty with he | hne
    · exact ⟨M, sA, sB, Y, hs, by rw [he]; exact Set.empty_subset _⟩
    · obtain ⟨z, t', ht', hder⟩ := cp_state_farkas hne hc (fun x hx => hd x (hsub hx))
      obtain ⟨hs', hpoly⟩ := cp_state_extend hs hder
      refine ⟨M + 1, _, _, _, hs', ?_⟩
      rw [hpoly]
      rintro x ⟨hx, hxc⟩
      exact ⟨hsub hx, le_trans hxc ht'⟩

lemma cp_state_to_proof {m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {M : ℕ}
    {sA : ℕ → Fin n → ℝ} {sB : ℕ → ℝ} {Y : ℕ → ℕ → ℝ} (hs : cpState A b (M + 1) sA sB Y) :
    IsCuttingPlaneProof A b (sA (m + M)) (sB (m + M)) :=
  ⟨M, sA, sB, fun k j => Y k j, hs.1, fun k hk => hs.2 k (by omega), rfl, rfl⟩

theorem cp_core {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hP : IsRationalPolytope (RobustToDynamics.polyhedron A b))
    {w : Fin n → ℝ} {t : ℝ} (hw : IsIntegralVector w)
    (hvalid : ∀ x ∈ RobustToDynamics.polyhedron A b, IsIntegralVector x → w ⬝ᵥ x ≤ t)
    (hw' : (RobustToDynamics.polyhedron A b).Nonempty ∨ ∃ y : Fin m → ℝ, 0 ≤ y ∧ y ᵥ* A = w) :
    ∃ M sA sB Y t', cpState A b (M + 1) sA sB Y ∧ sA (m + M) = w ∧ sB (m + M) = t' ∧ t' ≤ t := by
  obtain ⟨_, _, lo, up, hlu⟩ := hP
  have hclosed : IsClosed (RobustToDynamics.polyhedron A b) :=
    isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const
  have hcomp : IsCompact (RobustToDynamics.polyhedron A b) :=
    (isCompact_Icc (a := lo) (b := up)).of_isClosed_subset hclosed (fun x hx => hlu x hx)
  obtain ⟨T, hT, hTw⟩ := cp_lemmaW hcomp hw hvalid
  obtain ⟨M, sA, sB, Y, hs, hsub⟩ := cp_reach_to_state A b hT
  obtain ⟨z, t', ht', hder⟩ : ∃ (z : Fin (m + M) → ℝ) (t' : ℝ), t' ≤ t ∧
      IsDerivedCut (fun j : Fin (m + M) => sA j) (fun j : Fin (m + M) => sB j) z w t' := by
    rcases (cpPoly m M sA sB).eq_empty_or_nonempty with he | hne
    · obtain ⟨y0, hy0, hy0w⟩ : ∃ y0 : Fin m → ℝ, 0 ≤ y0 ∧ y0 ᵥ* A = w := by
        rcases hw' with hPne | h
        · obtain ⟨xm, hxm, hmax⟩ := hcomp.exists_isMaxOn hPne (cp_cont_dot w).continuousOn
          obtain ⟨p, hp, hpw, -⟩ :=
            (LinearOptimization.farkas_inequality_form A b w (w ⬝ᵥ xm) ⟨xm, hxm⟩).mp
              (fun x hx => hmax hx)
          exact ⟨p, hp, by rw [← hpw, mulVec_transpose]⟩
        · exact h
      exact cp_state_empty hs he hw hy0 hy0w t
    · obtain ⟨z, t', ht', hder⟩ := cp_state_farkas hne hw (d := t) (fun x hx => hTw x (hsub hx))
      exact ⟨z, t', ht'.trans (Int.floor_le t), hder⟩
  obtain ⟨hs', -⟩ := cp_state_extend hs hder
  exact ⟨M, _, _, _, t', hs', Function.update_self .., Function.update_self .., ht'⟩

theorem cp_completeness {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hP : IsRationalPolytope (RobustToDynamics.polyhedron A b))
    {w : Fin n → ℝ} {t : ℝ} (hw : IsIntegralVector w)
    (hvalid : ∀ x ∈ RobustToDynamics.polyhedron A b, IsIntegralVector x → w ⬝ᵥ x ≤ t)
    (hw' : (RobustToDynamics.polyhedron A b).Nonempty ∨ ∃ y : Fin m → ℝ, 0 ≤ y ∧ y ᵥ* A = w) :
    ∃ t' : ℝ, t' ≤ t ∧ IsCuttingPlaneProof A b w t' := by
  obtain ⟨M, sA, sB, Y, t', hs, hA, hB, ht'⟩ := cp_core A b hP hw hvalid hw'
  refine ⟨t', ht', ?_⟩
  have := cp_state_to_proof hs
  rwa [hA, hB] at this

theorem cp_refutation {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hP : IsRationalPolytope (RobustToDynamics.polyhedron A b))
    (hno : ∀ x ∈ RobustToDynamics.polyhedron A b, ¬ IsIntegralVector x) :
    IsCuttingPlaneProof A b 0 (-1) := by
  obtain ⟨M, sA, sB, Y, t', hs, hA, hB, ht'⟩ := cp_core A b hP (w := 0) (t := -1)
    (fun i => ⟨0, by simp⟩) (fun x hx hxi => absurd hxi (hno x hx))
    (Or.inr ⟨0, le_rfl, by simp⟩)
  have htneg : 0 < -t' := by linarith
  set z : Fin (m + (M + 1)) → ℝ := fun j => if (j : ℕ) = m + M then 1 / (-t') else 0 with hz
  have hfl : ⌊(-1 : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  have hder : IsDerivedCut (fun j : Fin (m + (M + 1)) => sA j) (fun j : Fin (m + (M + 1)) => sB j)
      z 0 (-1) := by
    refine ⟨fun j => ?_, ?_, fun i => ⟨0, by simp⟩, ?_⟩
    · simp only [hz]; split_ifs
      · exact le_of_lt (one_div_pos.mpr htneg)
      · exact le_rfl
    · symm
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : (j : ℕ) = m + M
      · show z j • sA j = 0
        rw [hj, hA, smul_zero]
      · simp only [hz, if_neg hj, zero_smul]
    · have hsum : ∑ j, z j * sB j = -1 := by
        rw [Finset.sum_eq_single (⟨m + M, by omega⟩ : Fin (m + (M + 1)))]
        · simp only [hz, if_pos rfl, hB]
          rw [div_mul_eq_mul_div, one_mul, div_neg, div_self (by linarith)]
        · intro j _ hj
          have : (j : ℕ) ≠ m + M := fun h => hj (Fin.ext h)
          simp only [hz, if_neg this, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, hfl]; push_cast; ring
  obtain ⟨hs', -⟩ := cp_state_extend hs hder
  have := cp_state_to_proof hs'
  rwa [Function.update_self, Function.update_self] at this

end CPReachSec

end CombOpt.ChvatalRank

open CombOpt.ChvatalRank in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hP : IsRationalPolytope (RobustToDynamics.polyhedron A b))
    {w : Fin n → ℝ} {t : ℝ} (hw : IsIntegralVector w)
    (hvalid : ∀ x ∈ RobustToDynamics.polyhedron A b, IsIntegralVector x → w ⬝ᵥ x ≤ t)
    (hw' : (RobustToDynamics.polyhedron A b).Nonempty ∨ ∃ y : Fin m → ℝ, 0 ≤ y ∧ y ᵥ* A = w) :
    ∃ t' : ℝ, t' ≤ t ∧ IsCuttingPlaneProof A b w t' :=
  cp_completeness A b hP hw hvalid hw'
