-- Prove2me | solution 1 for EthierKurtz.ItoV.isSourceLocalMartingale_add_sub
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:45:32.225365+00:00
-- url     : https://prove2.me/submissions/01592458-e3ec-476c-b620-e1e63fb3242a

import Mathlib
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Dyadic upper approximation of a random time. -/
noncomputable def dyUp (m : ℕ) (σ : Ω → WithTop ℝ≥0) : Ω → WithTop ℝ≥0 := fun ω =>
  (σ ω).map (fun x => ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m)

lemma dyUp_coe (m : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) (x : ℝ≥0) (h : σ ω = x) :
    dyUp m σ ω = (((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m : ℝ≥0) := by
  simp only [dyUp, h]; rfl

lemma dyUp_top (m : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) (h : σ ω = ⊤) : dyUp m σ ω = ⊤ := by
  simp [dyUp, h]

lemma le_ceil_div (m : ℕ) (x : ℝ≥0) : x ≤ ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

lemma ceil_div_le (m : ℕ) (x : ℝ≥0) :
    ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m ≤ x + 1 / 2 ^ m := by
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity), mul_comm]
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma le_dyUp (m : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : σ ω ≤ dyUp m σ ω := by
  cases h : σ ω with
  | top => rw [dyUp_top m σ ω h]
  | coe x => rw [dyUp_coe m σ ω x h]; exact_mod_cast le_ceil_div m x

lemma ceil_div_le_iff (m : ℕ) (x t : ℝ≥0) :
    ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m ≤ t ↔
      x ≤ ((⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ m := by
  have h2 : (0 : ℝ≥0) < 2 ^ m := by positivity
  rw [div_le_iff₀ h2, le_div_iff₀ h2, mul_comm t, mul_comm x]
  constructor
  · intro h
    have h1 : ⌈(2 : ℝ≥0) ^ m * x⌉₊ ≤ ⌊(2 : ℝ≥0) ^ m * t⌋₊ := Nat.le_floor h
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  · intro h
    have h1 : ⌈(2 : ℝ≥0) ^ m * x⌉₊ ≤ ⌊(2 : ℝ≥0) ^ m * t⌋₊ := Nat.ceil_le.mpr h
    exact (by exact_mod_cast h1 : (⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℝ≥0) ≤ ⌊(2 : ℝ≥0) ^ m * t⌋₊).trans
      (Nat.floor_le (by positivity))

lemma floor_div_le (m : ℕ) (t : ℝ≥0) : ((⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ m ≤ t := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (by positivity)

lemma isStoppingTime_dyUp {ℱ : Filtration ℝ≥0 m0} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (m : ℕ) : IsStoppingTime ℱ (dyUp m σ) := by
  intro t
  have : {ω | dyUp m σ ω ≤ t} =
      {ω | σ ω ≤ (((⌊(2 : ℝ≥0) ^ m * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ m : ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    cases h : σ ω with
    | top =>
      rw [dyUp_top m σ ω h]
      constructor <;> intro hh <;> exact absurd (top_le_iff.mp hh) WithTop.coe_ne_top.symm.symm
    | coe x =>
      rw [dyUp_coe m σ ω x h, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact ceil_div_le_iff m x t
  rw [this]
  exact ℱ.mono (floor_div_le m t) _ (hσ _)

lemma countable_range_dyUp (m : ℕ) (σ : Ω → WithTop ℝ≥0) : (Set.range (dyUp m σ)).Countable := by
  refine ((Set.countable_range (fun n : ℕ => ((n : ℝ≥0) / 2 ^ m : ℝ≥0))).image
    (fun x : ℝ≥0 => (x : WithTop ℝ≥0))).union (Set.countable_singleton ⊤) |>.mono ?_
  rintro _ ⟨ω, rfl⟩
  cases h : σ ω with
  | top => right; exact dyUp_top m σ ω h
  | coe x => left; exact ⟨_, ⟨_, rfl⟩, (dyUp_coe m σ ω x h).symm⟩

lemma tendsto_dyUp (σ : Ω → WithTop ℝ≥0) (ω : Ω) (x : ℝ≥0) (h : σ ω = x) :
    Tendsto (fun m => (dyUp m σ ω).untopA) atTop (𝓝 x) := by
  have e : ∀ m, (dyUp m σ ω).untopA = ((⌈(2 : ℝ≥0) ^ m * x⌉₊ : ℕ) : ℝ≥0) / 2 ^ m := by
    intro m; rw [dyUp_coe m σ ω x h]; exact WithTop.untopD_coe _ _
  simp_rw [e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (le_ceil_div · x)
    (ceil_div_le · x)
  have : Tendsto (fun m : ℕ => (1 : ℝ≥0) / 2 ^ m) atTop (𝓝 0) := by
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  simpa using tendsto_const_nhds.add this


variable {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m0}

@[simp] lemma untopA_coe_nn (a : ℝ≥0) : ((a : WithTop ℝ≥0)).untopA = a :=
  WithTop.untopD_coe _ a

lemma untopA_min_coe (y c : ℝ≥0) :
    (min (y : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA = min y c := by
  rw [← WithTop.coe_min, untopA_coe_nn]

/-- Convergence of the dyadic approximations of a stopped continuous martingale, at a fixed
time, in `L¹` (hence also integrability of the limit). -/
lemma stoppedValue_dyUp_L1 {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (c : ℝ≥0) :
    Integrable (stoppedProcess Y σ c) P ∧
      ∀ A : Set Ω, Tendsto (fun m => ∫ ω in A,
        stoppedValue Y (fun ω => min (dyUp m σ ω) (c : WithTop ℝ≥0)) ω ∂P) atTop
          (𝓝 (∫ ω in A, stoppedProcess Y σ c ω ∂P)) := by
  set τ : ℕ → Ω → WithTop ℝ≥0 := fun m ω => min (dyUp m σ ω) (c : WithTop ℝ≥0) with hτ
  have hτst : ∀ m, IsStoppingTime ℱ (τ m) := fun m => (isStoppingTime_dyUp hσ m).min_const c
  have hτle : ∀ m ω, τ m ω ≤ c := fun m ω => min_le_right _ _
  have hτcount : ∀ m, (Set.range (τ m)).Countable := by
    intro m
    refine ((countable_range_dyUp m σ).image (fun x => min x (c : WithTop ℝ≥0))).mono ?_
    rintro _ ⟨ω, rfl⟩; exact ⟨dyUp m σ ω, ⟨ω, rfl⟩, rfl⟩
  set f : ℕ → Ω → ℝ := fun m => stoppedValue Y (τ m) with hf
  set g : Ω → ℝ := stoppedProcess Y σ c with hg
  have hcond : ∀ m, f m =ᵐ[P] P[Y c | (hτst m).measurableSpace] := fun m =>
    hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτst m) (hτle m) (hτcount m)
  have hUI : UniformIntegrable f 1 P :=
    ((hY.integrable c).uniformIntegrable_condExp (fun m => (hτst m).measurableSpace_le)).ae_eq
      (fun m => (hcond m).symm)
  have hlim : ∀ ω, Tendsto (fun m => f m ω) atTop (𝓝 (g ω)) := by
    intro ω
    simp only [hf, hg, stoppedValue, stoppedProcess, hτ]
    cases h : σ ω with
    | top =>
      simp only [dyUp_top _ σ ω h, min_eq_right le_top]
      rw [min_eq_left le_top]
      exact tendsto_const_nhds
    | coe x =>
      have h1 := tendsto_dyUp σ ω x h
      have e : ∀ m, (min (dyUp m σ ω) (c : WithTop ℝ≥0)).untopA =
          min ((dyUp m σ ω).untopA) c := by
        intro m; rw [dyUp_coe m σ ω x h, untopA_min_coe, untopA_coe_nn]
      have h2 : Tendsto (fun m => (min (dyUp m σ ω) (c : WithTop ℝ≥0)).untopA) atTop
          (𝓝 (min x c)) := by
        simp_rw [e]; exact h1.min tendsto_const_nhds
      rw [min_comm, untopA_min_coe]
      exact ((hYc ω).tendsto _).comp h2
  have hfm : ∀ m, AEStronglyMeasurable (f m) P := fun m => hUI.1 m
  have hgmem : MemLp g 1 P := hUI.memLp_of_tendstoInMeasure
    (tendstoInMeasure_of_tendsto_ae hfm (ae_of_all _ hlim))
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hfm hgmem hUI.2.1
    (ae_of_all _ hlim)
  refine ⟨memLp_one_iff_integrable.mp hgmem, fun A => ?_⟩
  refine tendsto_setIntegral_of_L1 g hgmem.1 (Eventually.of_forall fun m =>
    memLp_one_iff_integrable.mp (hUI.memLp m)) ?_ A
  simp_rw [← eLpNorm_one_eq_lintegral_enorm]
  exact hL1


lemma integrable_stoppedValue_cr {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {n : ℝ≥0} (hτle : ∀ ω, τ ω ≤ n)
    (hc : (Set.range τ).Countable) : Integrable (stoppedValue Y τ) P :=
  integrable_condExp.congr
    (hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hτle hc).symm

/-- Optional sampling between a constant time and a later bounded countable-range time. -/
lemma setIntegral_stoppedValue_eq {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) {a b : ℝ≥0} (haρ : ∀ ω, (a : WithTop ℝ≥0) ≤ ρ ω)
    (hρb : ∀ ω, ρ ω ≤ b) (hc : (Set.range ρ).Countable) {A : Set Ω}
    (hA : MeasurableSet[ℱ a] A) :
    ∫ ω in A, stoppedValue Y ρ ω ∂P = ∫ ω in A, Y a ω ∂P := by
  have hconst : IsStoppingTime ℱ (fun _ : Ω => (a : WithTop ℝ≥0)) := isStoppingTime_const ℱ a
  have h := hY.stoppedValue_ae_eq_condExp_of_le_of_countable_range hρ hconst haρ hρb hc
    (by
      refine (Set.countable_singleton (a : WithTop ℝ≥0)).mono ?_
      rintro _ ⟨ω, rfl⟩; rfl)
  rw [IsStoppingTime.measurableSpace_const] at h
  have hint := integrable_stoppedValue_cr hY hρ hρb hc
  rw [← setIntegral_condExp (ℱ.le a) hint hA]
  refine setIntegral_congr_ae (ℱ.le a A hA) ?_
  filter_upwards [h] with ω hω _
  rw [← hω]; rfl

/-- **Optional stopping in continuous time**: a martingale with continuous paths stopped at a
stopping time is a martingale (no right-continuity of the filtration is needed). -/
theorem martingale_stoppedProcess_of_continuous {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y ℱ P)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) :
    Martingale (stoppedProcess Y σ) ℱ P := by
  have hadapt : StronglyAdapted ℱ (stoppedProcess Y σ) :=
    (hY.stronglyAdapted.isStronglyProgressive_of_continuous hYc).stronglyAdapted_stoppedProcess hσ
  refine ⟨hadapt, fun a b hab => ?_⟩
  obtain ⟨hib, hlimb⟩ := stoppedValue_dyUp_L1 hY hYc hσ b
  obtain ⟨hia, hlima⟩ := stoppedValue_dyUp_L1 hY hYc hσ a
  have key : ∀ A, MeasurableSet[ℱ a] A →
      ∫ ω in A, stoppedProcess Y σ b ω ∂P = ∫ ω in A, stoppedProcess Y σ a ω ∂P := by
    intro A hA
    have heq : ∀ m, ∫ ω in A, stoppedValue Y (fun ω => min (dyUp m σ ω) (b : WithTop ℝ≥0)) ω ∂P =
        ∫ ω in A, stoppedValue Y (fun ω => min (dyUp m σ ω) (a : WithTop ℝ≥0)) ω ∂P := by
      intro m
      have hd := isStoppingTime_dyUp hσ m
      have hdc := countable_range_dyUp m σ
      set τb : Ω → WithTop ℝ≥0 := fun ω => min (dyUp m σ ω) (b : WithTop ℝ≥0)
      set τa : Ω → WithTop ℝ≥0 := fun ω => min (dyUp m σ ω) (a : WithTop ℝ≥0)
      set ρ : Ω → WithTop ℝ≥0 := fun ω => max (τb ω) (a : WithTop ℝ≥0)
      have hτb : IsStoppingTime ℱ τb := hd.min_const b
      have hτa : IsStoppingTime ℱ τa := hd.min_const a
      have hρ : IsStoppingTime ℱ ρ := hτb.max_const a
      have hcnt : ∀ c : ℝ≥0, (Set.range (fun ω => min (dyUp m σ ω) (c : WithTop ℝ≥0))).Countable :=
        fun c => (hdc.image (fun x => min x (c : WithTop ℝ≥0))).mono (by
          rintro _ ⟨ω, rfl⟩; exact ⟨dyUp m σ ω, ⟨ω, rfl⟩, rfl⟩)
      have hρc : (Set.range ρ).Countable :=
        ((hcnt b).image (fun x => max x (a : WithTop ℝ≥0))).mono (by
          rintro _ ⟨ω, rfl⟩; exact ⟨τb ω, ⟨ω, rfl⟩, rfl⟩)
      have hρb : ∀ ω, ρ ω ≤ b := fun ω => max_le (min_le_right _ _) (by exact_mod_cast hab)
      have haρ : ∀ ω, (a : WithTop ℝ≥0) ≤ ρ ω := fun ω => le_max_right _ _
      have hib' := integrable_stoppedValue_cr hY hτb (fun ω => min_le_right _ _) (hcnt b)
      have hia' := integrable_stoppedValue_cr hY hτa (fun ω => min_le_right _ _) (hcnt a)
      have hiρ := integrable_stoppedValue_cr hY hρ hρb hρc
      have hpt : ∀ ω, stoppedValue Y τb ω - stoppedValue Y τa ω = stoppedValue Y ρ ω - Y a ω := by
        intro ω
        simp only [stoppedValue, τb, τa, ρ]
        rcases le_or_gt (dyUp m σ ω) (a : WithTop ℝ≥0) with h | h
        · have hb' : dyUp m σ ω ≤ (b : WithTop ℝ≥0) := h.trans (by exact_mod_cast hab)
          rw [min_eq_left hb', min_eq_left h, max_eq_right h, sub_self]
          exact (sub_eq_zero.mpr rfl).symm
        · have h1 : (a : WithTop ℝ≥0) ≤ min (dyUp m σ ω) (b : WithTop ℝ≥0) :=
            le_min h.le (by exact_mod_cast hab)
          rw [min_eq_right h.le, max_eq_left h1]; rfl
      have h1 : ∫ ω in A, (stoppedValue Y τb ω - stoppedValue Y τa ω) ∂P = 0 := by
        simp_rw [hpt]
        rw [integral_sub hiρ.integrableOn (hY.integrable a).integrableOn,
          setIntegral_stoppedValue_eq hY hρ haρ hρb hρc hA, sub_self]
      rw [integral_sub hib'.integrableOn hia'.integrableOn] at h1
      linarith
    exact tendsto_nhds_unique (hlimb A) ((hlima A).congr (fun m => (heq m).symm))
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) hib (fun s _ _ => hia.integrableOn)
    (fun s hs _ => (key s hs).symm) (hadapt a).aestronglyMeasurable).symm

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma stoppedProcess_coe_eq {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {x : ℝ≥0}
    (h : τ ω = x) (t : ℝ≥0) : stoppedProcess Y τ t ω = Y (min t x) ω := by
  simp only [stoppedProcess, h]
  rw [← WithTop.coe_min]; rfl

lemma stoppedProcess_top_eq {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : τ ω = ⊤) (t : ℝ≥0) : stoppedProcess Y τ t ω = Y t ω := by
  simp only [stoppedProcess, h, min_top_right]; rfl

lemma continuous_stoppedProcess {Y : ℝ≥0 → Ω → ℝ} (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : Continuous (fun t => stoppedProcess Y τ t ω) := by
  cases h : τ ω with
  | top => simp_rw [stoppedProcess_top_eq h]; exact hYc ω
  | coe x =>
    simp_rw [stoppedProcess_coe_eq h]
    exact (hYc ω).comp (continuous_id.min continuous_const)

lemma stoppedProcess_of_lt {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (h : (t : WithTop ℝ≥0) ≤ τ ω) : stoppedProcess Y τ t ω = Y t ω := by
  simp only [stoppedProcess, min_eq_left h]; rfl

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma stopped_mart_min {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m0}
    {M : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω)) {τ σ : Ω → WithTop ℝ≥0}
    (hτm : Martingale (stoppedProcess M τ) ℱ P) (hσ : IsStoppingTime ℱ σ) :
    Martingale (stoppedProcess M (fun ω => min (τ ω) (σ ω))) ℱ P := by
  have h := martingale_stoppedProcess_of_continuous hτm (continuous_stoppedProcess hMc τ) hσ
  rw [stoppedProcess_stoppedProcess] at h
  have e : (σ ⊓ τ) = fun ω => min (τ ω) (σ ω) := by funext ω; exact inf_comm _ _
  rwa [e] at h

lemma isSourceLocalMartingale_add_sub {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 m0} {M M' : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hM'c : ∀ ω, Continuous (fun t => M' t ω)) (hM : IsSourceLocalMartingale P ℱ M)
    (hM' : IsSourceLocalMartingale P ℱ M') :
    IsSourceLocalMartingale P ℱ (fun t ω => M t ω + M' t ω) ∧
      IsSourceLocalMartingale P ℱ (fun t ω => M t ω - M' t ω) := by
  obtain ⟨τ, hτ, hτm⟩ := hM
  obtain ⟨σ, hσ, hσm⟩ := hM'
  have hρ : IsLocalizingSequence ℱ (min τ σ) P := hτ.min hσ
  have h1 : ∀ n, Martingale (stoppedProcess M (fun ω => min (τ n ω) (σ n ω))) ℱ P := fun n =>
    stopped_mart_min hMc (hτm n) (hσ.isStoppingTime n)
  have h2 : ∀ n, Martingale (stoppedProcess M' (fun ω => min (τ n ω) (σ n ω))) ℱ P := by
    intro n
    have := stopped_mart_min hM'c (hσm n) (hτ.isStoppingTime n)
    have e : (fun ω => min (σ n ω) (τ n ω)) = fun ω => min (τ n ω) (σ n ω) := by
      funext ω; exact min_comm _ _
    rwa [e] at this
  refine ⟨⟨min τ σ, hρ, fun n => ?_⟩, ⟨min τ σ, hρ, fun n => ?_⟩⟩
  · have e : stoppedProcess (fun t ω => M t ω + M' t ω) ((min τ σ) n) =
        stoppedProcess M (fun ω => min (τ n ω) (σ n ω)) +
          stoppedProcess M' (fun ω => min (τ n ω) (σ n ω)) := by
      funext t ω; simp [stoppedProcess]
    rw [e]; exact (h1 n).add (h2 n)
  · have e : stoppedProcess (fun t ω => M t ω - M' t ω) ((min τ σ) n) =
        stoppedProcess M (fun ω => min (τ n ω) (σ n ω)) -
          stoppedProcess M' (fun ω => min (τ n ω) (σ n ω)) := by
      funext t ω; simp [stoppedProcess]
    rw [e]; exact (h1 n).sub (h2 n)

end EthierKurtz.ItoAux


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (M M' : ℝ≥0 → Ω → ℝ) (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hM'c : ∀ ω, Continuous (fun t => M' t ω))
    (hM : EthierKurtz.IsSourceLocalMartingale P ℱ M)
    (hM' : EthierKurtz.IsSourceLocalMartingale P ℱ M') :
    EthierKurtz.IsSourceLocalMartingale P ℱ (fun t ω => M t ω + M' t ω) ∧
      EthierKurtz.IsSourceLocalMartingale P ℱ (fun t ω => M t ω - M' t ω) :=
  EthierKurtz.ItoAux.isSourceLocalMartingale_add_sub hMc hM'c hM hM'
