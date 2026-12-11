-- Prove2me | solution 1 for HyperbolicBackstepping.Kernel.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:11:57.452166+00:00
-- url     : https://prove2.me/submissions/ed4f23d7-32c7-4578-ab1d-2469fb45bec8

import Mathlib
import Definitions.hex_28.hex_b2.Def_HyperbolicBackstepping_Kernel_Goursat
open Set intervalIntegral MeasureTheory Filter Topology
namespace HyperbolicBackstepping.Kernel
noncomputable section
variable (D : GoursatData)
lemma hcont (u : ℝ → ℝ) (hu : ContinuousOn u (Icc (0:ℝ) 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < u x) :
    ContinuousOn (fun x => 1 / u x) (Icc (0:ℝ) 1) := by
  have h := hu.inv₀ (fun x hx => ne_of_gt (hpos x hx))
  have he : (fun x => 1 / u x) = u⁻¹ := by funext x; simp [Pi.inv_apply, one_div]
  rw [he]; exact h
lemma hint (u : ℝ → ℝ) (hu : ContinuousOn u (Icc (0:ℝ) 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < u x) :
    IntervalIntegrable (fun x => 1 / u x) volume 0 1 :=
  (hcont u hu hpos).intervalIntegrable_of_Icc (by norm_num)
lemma hphi_cont (u : ℝ → ℝ) (hu : ContinuousOn u (Icc (0:ℝ) 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < u x) :
    ContinuousOn (fun x => ∫ z in (0:ℝ)..x, 1 / u z) (Icc (0:ℝ) 1) := by
  have hi := hint u hu hpos
  have hI : IntegrableOn (fun x => 1 / u x) (uIcc (0:ℝ) 1) volume := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hi
  have h := continuousOn_primitive_interval (μ := volume) (f := fun x => 1 / u x) (a := (0:ℝ)) (b := 1) hI
  simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using h
lemma hphi1cont : ContinuousOn (phi1 D) (Icc (0:ℝ) 1) := hphi_cont D.eps1 D.eps1_cont D.eps1_pos
lemma hphi2cont : ContinuousOn (phi2 D) (Icc (0:ℝ) 1) := hphi_cont D.eps2 D.eps2_cont D.eps2_pos
lemma hphi3cont : ContinuousOn (phi3 D) (Icc (0:ℝ) 1) := by
  have := (hphi1cont D).add (hphi2cont D)
  have he : phi3 D = fun x => phi1 D x + phi2 D x := rfl
  rw [he]; exact this
-- strict mono
lemma hphi_strict (u : ℝ → ℝ) (hu : ContinuousOn u (Icc (0:ℝ) 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < u x) :
    StrictMonoOn (fun x => ∫ z in (0:ℝ)..x, 1 / u z) (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  simp only [mem_Icc] at ha hb
  have hsplit : (∫ z in (0:ℝ)..b, 1 / u z) = (∫ z in (0:ℝ)..a, 1 / u z) + ∫ z in a..b, 1 / u z := by
    have h0a : IntervalIntegrable (fun x => 1 / u x) volume 0 a := by
      apply ContinuousOn.intervalIntegrable_of_Icc ha.1
      apply ContinuousOn.mono _ (Icc_subset_Icc le_rfl ha.2)
      exact hcont u hu hpos
    have hab2 : IntervalIntegrable (fun x => 1 / u x) volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab.le
      apply ContinuousOn.mono _ (Icc_subset_Icc ha.1 hb.2)
      exact hcont u hu hpos
    rw [← integral_add_adjacent_intervals h0a hab2]
  show (∫ z in (0:ℝ)..a, 1 / u z) < (∫ z in (0:ℝ)..b, 1 / u z)
  rw [hsplit]
  have hposint : 0 < ∫ z in a..b, 1 / u z := by
    apply integral_pos hab
    · apply ContinuousOn.mono _ (Icc_subset_Icc ha.1 hb.2); exact hcont u hu hpos
    · intro x hx; exact le_of_lt (one_div_pos.mpr (hpos x ⟨le_trans ha.1 hx.1.le, le_trans hx.2 hb.2⟩))
    · exact ⟨a, ⟨le_rfl, hab.le⟩, one_div_pos.mpr (hpos a ha)⟩
  linarith
lemma hphi1strict : StrictMonoOn (phi1 D) (Icc (0:ℝ) 1) := hphi_strict D.eps1 D.eps1_cont D.eps1_pos
lemma hphi2strict : StrictMonoOn (phi2 D) (Icc (0:ℝ) 1) := hphi_strict D.eps2 D.eps2_cont D.eps2_pos
lemma hphi3strict : StrictMonoOn (phi3 D) (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  simp only [phi3]
  have h1 := hphi1strict D ha hb hab
  have h2 := hphi2strict D ha hb hab
  linarith
-- phi1 0 = 0
lemma hphi1_zero : phi1 D 0 = 0 := by simp [phi1]
lemma hphi2_zero : phi2 D 0 = 0 := by simp [phi2]

lemma hphi1_surj : SurjOn (phi1 D) (Icc 0 1) (Icc (phi1 D 0) (phi1 D 1)) := by
  intro y hy
  have hIVT := intermediate_value_Icc (a := (0:ℝ)) (b := 1) (by norm_num) (f := phi1 D) (hphi1cont D)
  have : y ∈ phi1 D '' Icc 0 1 := hIVT hy
  exact this


lemma hphi_range (f : ℝ → ℝ) (hfcont : ContinuousOn f (Icc (0:ℝ) 1)) (hfmono : StrictMonoOn f (Icc (0:ℝ) 1)) :
    f '' Icc (0:ℝ) 1 = Icc (f 0) (f 1) := by
  apply Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨hfmono.monotoneOn (by norm_num) ha ha.1, hfmono.monotoneOn ha (by norm_num) ha.2⟩
  · intro z hz
    exact intermediate_value_Icc (a := (0:ℝ)) (b := 1) (by norm_num) hfcont hz



lemma hinv_cont_generic (f : ℝ → ℝ) (hfcont : ContinuousOn f (Icc (0:ℝ) 1))
    (hfmono : StrictMonoOn f (Icc (0:ℝ) 1)) :
    ContinuousOn (phiInv f) (f '' Icc (0:ℝ) 1) := by
  have hrange := hphi_range f hfcont hfmono
  have hval : ∀ x ∈ Icc (0:ℝ) 1, phiInv f (f x) = x := by
    intro x hx
    have h1 : f (phiInv f (f x)) = f x := Function.invFunOn_apply_eq hx
    have hmem : phiInv f (f x) ∈ Icc (0:ℝ) 1 := Function.invFunOn_apply_mem hx
    exact hfmono.injOn hmem hx h1
  have hinv_lt : ∀ {y z : ℝ}, y ∈ f '' Icc (0:ℝ) 1 → z ∈ f '' Icc (0:ℝ) 1 → y < z →
      phiInv f y < phiInv f z := by
    intro y z hy hz hyz
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨b, hb, rfl⟩ := hz
    rw [hval a ha, hval b hb]
    exact (hfmono.lt_iff_lt ha hb).mp hyz
  have hinv_le : ∀ {y z : ℝ}, y ∈ f '' Icc (0:ℝ) 1 → z ∈ f '' Icc (0:ℝ) 1 → y ≤ z →
      phiInv f y ≤ phiInv f z := by
    intro y z hy hz hyz
    rcases hyz.lt_or_eq with h | h
    · exact le_of_lt (hinv_lt hy hz h)
    · rw [h]
  intro y hy
  rw [hrange] at hy
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1) (by norm_num) hfcont hy
  -- hfx : f x = y ; use congruence to replace y
  have hy_eq : y = f x := hfx.symm
  subst hy_eq
  have hxval : phiInv f (f x) = x := hval x hx
  rw [hrange]
  show Tendsto (phiInv f) (𝓝[Icc (f 0) (f 1)] (f x)) (𝓝 (phiInv f (f x)))
  rw [hxval, tendsto_order]
  constructor
  · intro a' ha'
    -- a' < x, need eventually phiInv f z > a' for z near f x in Icc
    by_cases ha0 : a' < 0
    · have : ∀ᶠ z in 𝓝[Icc (f 0) (f 1)] (f x), phiInv f z ∈ Icc (0:ℝ) 1 := by
        apply eventually_nhdsWithin_of_forall
        intro z hz
        rw [← hrange] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        rw [hval w hw]; exact hw
      filter_upwards [this] with z hz using lt_of_lt_of_le ha0 hz.1
    · -- 0 ≤ a' < x; take z > f a' (a' ∈ [0,1] since a'<x≤1)
      have ha'mem : a' ∈ Icc (0:ℝ) 1 := ⟨le_of_not_gt ha0, le_trans ha'.le hx.2⟩
      -- neighborhood: Ioi (f a') is a nhdsWithin set at f x since f a' < f x
      have hlt : f a' < f x := hfmono ha'mem hx ha'
      have hnhds : Set.Ioi (f a') ∈ 𝓝[Icc (f 0) (f 1)] (f x) := by
        apply mem_nhdsWithin_of_mem_nhds
        exact Ioi_mem_nhds hlt
      filter_upwards [hnhds, self_mem_nhdsWithin] with z hz hzIcc
      have hzmem : z ∈ f '' Icc (0:ℝ) 1 := by rw [hrange]; exact hzIcc
      have hfamem : f a' ∈ f '' Icc (0:ℝ) 1 := ⟨a', ha'mem, rfl⟩
      have h2 := hinv_lt hfamem hzmem hz
      rw [hval a' ha'mem] at h2
      exact h2
  · intro a' ha'
    by_cases ha1 : 1 < a'
    · have : ∀ᶠ z in 𝓝[Icc (f 0) (f 1)] (f x), phiInv f z ∈ Icc (0:ℝ) 1 := by
        apply eventually_nhdsWithin_of_forall
        intro z hz
        rw [← hrange] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        rw [hval w hw]; exact hw
      filter_upwards [this] with z hz using lt_of_le_of_lt hz.2 ha1
    · have ha'mem : a' ∈ Icc (0:ℝ) 1 := ⟨le_trans hx.1 ha'.le, le_of_not_gt ha1⟩
      have hlt : f x < f a' := hfmono hx ha'mem ha'
      have hnhds : Set.Iio (f a') ∈ 𝓝[Icc (f 0) (f 1)] (f x) := by
        apply mem_nhdsWithin_of_mem_nhds
        exact Iio_mem_nhds hlt
      filter_upwards [hnhds, self_mem_nhdsWithin] with z hz hzIcc
      have hzmem : z ∈ f '' Icc (0:ℝ) 1 := by rw [hrange]; exact hzIcc
      have hfamem : f a' ∈ f '' Icc (0:ℝ) 1 := ⟨a', ha'mem, rfl⟩
      have hfxmem : f x ∈ f '' Icc (0:ℝ) 1 := ⟨x, hx, rfl⟩
      have h2 := hinv_lt hzmem hfamem hz
      rw [hval a' ha'mem] at h2
      exact h2


lemma hphi1_inv_cont : ContinuousOn (phiInv (phi1 D)) (phi1 D '' Icc (0:ℝ) 1) :=
  hinv_cont_generic (phi1 D) (hphi1cont D) (hphi1strict D)
lemma hphi2_inv_cont : ContinuousOn (phiInv (phi2 D)) (phi2 D '' Icc (0:ℝ) 1) :=
  hinv_cont_generic (phi2 D) (hphi2cont D) (hphi2strict D)
lemma hphi3_inv_cont : ContinuousOn (phiInv (phi3 D)) (phi3 D '' Icc (0:ℝ) 1) :=
  hinv_cont_generic (phi3 D) (hphi3cont D) (hphi3strict D)
lemma hphi1_range : phi1 D '' Icc (0:ℝ) 1 = Icc (phi1 D 0) (phi1 D 1) :=
  hphi_range (phi1 D) (hphi1cont D) (hphi1strict D)
lemma hphi2_range : phi2 D '' Icc (0:ℝ) 1 = Icc (phi2 D 0) (phi2 D 1) :=
  hphi_range (phi2 D) (hphi2cont D) (hphi2strict D)
lemma hphi3_range : phi3 D '' Icc (0:ℝ) 1 = Icc (phi3 D 0) (phi3 D 1) :=
  hphi_range (phi3 D) (hphi3cont D) (hphi3strict D)
lemma hphi3_zero : phi3 D 0 = 0 := by simp [phi3, hphi1_zero D, hphi2_zero D]
-- pointwise inverse facts for phi1, phi2, phi3
lemma hphi1_inv_val {y : ℝ} (hy : y ∈ phi1 D '' Icc (0:ℝ) 1) : phi1 D (phiInv (phi1 D) y) = y :=
  Function.invFunOn_eq hy
lemma hphi1_inv_mem {y : ℝ} (hy : y ∈ phi1 D '' Icc (0:ℝ) 1) : phiInv (phi1 D) y ∈ Icc (0:ℝ) 1 :=
  Function.invFunOn_mem hy
lemma hphi2_inv_val {y : ℝ} (hy : y ∈ phi2 D '' Icc (0:ℝ) 1) : phi2 D (phiInv (phi2 D) y) = y :=
  Function.invFunOn_eq hy
lemma hphi2_inv_mem {y : ℝ} (hy : y ∈ phi2 D '' Icc (0:ℝ) 1) : phiInv (phi2 D) y ∈ Icc (0:ℝ) 1 :=
  Function.invFunOn_mem hy
lemma hphi3_inv_val {y : ℝ} (hy : y ∈ phi3 D '' Icc (0:ℝ) 1) : phi3 D (phiInv (phi3 D) y) = y :=
  Function.invFunOn_eq hy
lemma hphi3_inv_mem {y : ℝ} (hy : y ∈ phi3 D '' Icc (0:ℝ) 1) : phiInv (phi3 D) y ∈ Icc (0:ℝ) 1 :=
  Function.invFunOn_mem hy
lemma hphi1_inv_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : phiInv (phi1 D) (phi1 D x) = x := by
  have h1 : phi1 D (phiInv (phi1 D) (phi1 D x)) = phi1 D x := Function.invFunOn_apply_eq hx
  have hmem : phiInv (phi1 D) (phi1 D x) ∈ Icc (0:ℝ) 1 := Function.invFunOn_apply_mem hx
  exact (hphi1strict D).injOn hmem hx h1
lemma hphi2_inv_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : phiInv (phi2 D) (phi2 D x) = x := by
  have h1 : phi2 D (phiInv (phi2 D) (phi2 D x)) = phi2 D x := Function.invFunOn_apply_eq hx
  have hmem : phiInv (phi2 D) (phi2 D x) ∈ Icc (0:ℝ) 1 := Function.invFunOn_apply_mem hx
  exact (hphi2strict D).injOn hmem hx h1
lemma hphi3_inv_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : phiInv (phi3 D) (phi3 D x) = x := by
  have h1 : phi3 D (phiInv (phi3 D) (phi3 D x)) = phi3 D x := Function.invFunOn_apply_eq hx
  have hmem : phiInv (phi3 D) (phi3 D x) ∈ Icc (0:ℝ) 1 := Function.invFunOn_apply_mem hx
  exact (hphi3strict D).injOn hmem hx h1
-- monotonicity helpers on [0,1]
lemma hphi1_mono : MonotoneOn (phi1 D) (Icc (0:ℝ) 1) := (hphi1strict D).monotoneOn
lemma hphi2_mono : MonotoneOn (phi2 D) (Icc (0:ℝ) 1) := (hphi2strict D).monotoneOn
lemma hphi3_mono : MonotoneOn (phi3 D) (Icc (0:ℝ) 1) := (hphi3strict D).monotoneOn
lemma hphi1_le_iff {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    phi1 D a ≤ phi1 D b ↔ a ≤ b := (hphi1strict D).le_iff_le ha hb
lemma hphi2_le_iff {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    phi2 D a ≤ phi2 D b ↔ a ≤ b := (hphi2strict D).le_iff_le ha hb
lemma hphi3_le_iff {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    phi3 D a ≤ phi3 D b ↔ a ≤ b := (hphi3strict D).le_iff_le ha hb


-- start2 / start3 membership and defining relations, for (x,xi) in Tri
lemma hTri_mem {x ξ : ℝ} (h : (x, ξ) ∈ Tri) : ξ ∈ Icc (0:ℝ) 1 ∧ x ∈ Icc (0:ℝ) 1 ∧ ξ ≤ x := by
  have h1 : 0 ≤ ξ := h.1
  have h2 : ξ ≤ x := h.2.1
  have h3 : x ≤ 1 := h.2.2
  exact ⟨⟨h1, le_trans h2 h3⟩, ⟨le_trans h1 h2, h3⟩, h2⟩
lemma hstart2_mem {x ξ : ℝ} (h : (x, ξ) ∈ Tri) : start2 D x ξ ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  have hy_mem : phi1 D x + phi2 D ξ ∈ phi3 D '' Icc (0:ℝ) 1 := by
    rw [hphi3_range D]
    constructor
    · -- phi3 0 = 0 ≤ phi1 x + phi2 ξ
      rw [hphi3_zero D]
      have h1 : 0 ≤ phi1 D x := by
        have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hx01 hx01.1
        rwa [hphi1_zero D] at this
      have h2 : 0 ≤ phi2 D ξ := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
        rwa [hphi2_zero D] at this
      linarith
    · -- phi1 x + phi2 ξ ≤ phi3 1 = phi1 1 + phi2 1
      have h3 : phi3 D 1 = phi1 D 1 + phi2 D 1 := rfl
      rw [h3]
      have h4 : phi1 D x ≤ phi1 D 1 := hphi1_mono D hx01 (by norm_num) hx01.2
      have h5 : phi2 D ξ ≤ phi2 D 1 := hphi2_mono D hξ01 (by norm_num) hξ01.2
      linarith
  exact hphi3_inv_mem D hy_mem
lemma hstart2_val {x ξ : ℝ} (h : (x, ξ) ∈ Tri) :
    phi1 D x + phi2 D ξ = phi3 D (start2 D x ξ) := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  have hy_mem : phi1 D x + phi2 D ξ ∈ phi3 D '' Icc (0:ℝ) 1 := by
    rw [hphi3_range D]
    constructor
    · rw [hphi3_zero D]
      have h1 : 0 ≤ phi1 D x := by
        have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hx01 hx01.1
        rwa [hphi1_zero D] at this
      have h2 : 0 ≤ phi2 D ξ := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
        rwa [hphi2_zero D] at this
      linarith
    · have h3 : phi3 D 1 = phi1 D 1 + phi2 D 1 := rfl
      rw [h3]
      have h4 : phi1 D x ≤ phi1 D 1 := hphi1_mono D hx01 (by norm_num) hx01.2
      have h5 : phi2 D ξ ≤ phi2 D 1 := hphi2_mono D hξ01 (by norm_num) hξ01.2
      linarith
  have := hphi3_inv_val D hy_mem
  rw [← this]; rfl
lemma hstart3_mem {x ξ : ℝ} (h : (x, ξ) ∈ Tri) : start3 D x ξ ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  have hy_mem : phi2 D x + phi1 D ξ ∈ phi3 D '' Icc (0:ℝ) 1 := by
    rw [hphi3_range D]
    constructor
    · rw [hphi3_zero D]
      have h1 : 0 ≤ phi2 D x := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hx01 hx01.1
        rwa [hphi2_zero D] at this
      have h2 : 0 ≤ phi1 D ξ := by
        have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
        rwa [hphi1_zero D] at this
      linarith
    · have h3 : phi3 D 1 = phi1 D 1 + phi2 D 1 := rfl
      rw [h3]
      have h4 : phi2 D x ≤ phi2 D 1 := hphi2_mono D hx01 (by norm_num) hx01.2
      have h5 : phi1 D ξ ≤ phi1 D 1 := hphi1_mono D hξ01 (by norm_num) hξ01.2
      linarith
  exact hphi3_inv_mem D hy_mem
lemma hstart3_val {x ξ : ℝ} (h : (x, ξ) ∈ Tri) :
    phi2 D x + phi1 D ξ = phi3 D (start3 D x ξ) := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  have hy_mem : phi2 D x + phi1 D ξ ∈ phi3 D '' Icc (0:ℝ) 1 := by
    rw [hphi3_range D]
    constructor
    · rw [hphi3_zero D]
      have h1 : 0 ≤ phi2 D x := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hx01 hx01.1
        rwa [hphi2_zero D] at this
      have h2 : 0 ≤ phi1 D ξ := by
        have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
        rwa [hphi1_zero D] at this
      linarith
    · have h3 : phi3 D 1 = phi1 D 1 + phi2 D 1 := rfl
      rw [h3]
      have h4 : phi2 D x ≤ phi2 D 1 := hphi2_mono D hx01 (by norm_num) hx01.2
      have h5 : phi1 D ξ ≤ phi1 D 1 := hphi1_mono D hξ01 (by norm_num) hξ01.2
      linarith
  have := hphi3_inv_val D hy_mem
  rw [← this]; rfl
-- bounds for starts: ξ ≤ start2 ≤ x, ξ ≤ start3 ≤ x
lemma hstart2_bounds {x ξ : ℝ} (h : (x, ξ) ∈ Tri) :
    ξ ≤ start2 D x ξ ∧ start2 D x ξ ≤ x := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  have hs_mem := hstart2_mem D h
  have hval := hstart2_val D h
  -- phi3 ξ ≤ phi3 start2  iff ξ ≤ start2 ; phi3 ξ = phi1 ξ+phi2 ξ ≤ phi1 x+phi2 ξ
  have hle1 : phi3 D ξ ≤ phi3 D (start2 D x ξ) := by
    rw [← hval]
    have hmono : phi1 D ξ ≤ phi1 D x := hphi1_mono D hξ01 hx01 hξx
    have e1 : phi3 D ξ = phi1 D ξ + phi2 D ξ := rfl
    rw [e1]; linarith
  have hle2 : phi3 D (start2 D x ξ) ≤ phi3 D x := by
    rw [← hval]
    have hmono' : phi2 D ξ ≤ phi2 D x := hphi2_mono D hξ01 hx01 hξx
    have e2 : phi3 D x = phi1 D x + phi2 D x := rfl
    rw [e2]; linarith
  exact ⟨(hphi3_le_iff D hξ01 hs_mem).mp hle1, (hphi3_le_iff D hs_mem hx01).mp hle2⟩
lemma hstart3_bounds {x ξ : ℝ} (h : (x, ξ) ∈ Tri) :
    ξ ≤ start3 D x ξ ∧ start3 D x ξ ≤ x := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  have hs_mem := hstart3_mem D h
  have hval := hstart3_val D h
  have hle1 : phi3 D ξ ≤ phi3 D (start3 D x ξ) := by
    rw [← hval]
    have hmono : phi2 D ξ ≤ phi2 D x := hphi2_mono D hξ01 hx01 hξx
    have e1 : phi3 D ξ = phi1 D ξ + phi2 D ξ := rfl
    rw [e1]; linarith
  have hle2 : phi3 D (start3 D x ξ) ≤ phi3 D x := by
    rw [← hval]
    have hmono : phi1 D ξ ≤ phi1 D x := hphi1_mono D hξ01 hx01 hξx
    have e2 : phi3 D x = phi1 D x + phi2 D x := rfl
    rw [e2]; linarith
  exact ⟨(hphi3_le_iff D hξ01 hs_mem).mp hle1, (hphi3_le_iff D hs_mem hx01).mp hle2⟩


-- sF values and nonnegativity
lemma hsF_apply {j : Fin 4} {x ξ : ℝ} :
    sF D j x ξ =
      if j = 0 then phi1 D ξ
      else if j = 1 then phi1 D x - phi1 D (start2 D x ξ)
      else if j = 2 then phi2 D x - phi2 D (start3 D x ξ)
      else phi2 D ξ := rfl
lemma hsF0 {x ξ : ℝ} : sF D 0 x ξ = phi1 D ξ := rfl
lemma hsF1 {x ξ : ℝ} : sF D 1 x ξ = phi1 D x - phi1 D (start2 D x ξ) := by
  unfold sF
  rw [if_neg (by decide : ¬ ((1 : Fin 4) = 0)), if_pos rfl]
lemma hsF2 {x ξ : ℝ} : sF D 2 x ξ = phi2 D x - phi2 D (start3 D x ξ) := by
  unfold sF
  rw [if_neg (by decide : ¬ ((2 : Fin 4) = 0)), if_neg (by decide : ¬ ((2 : Fin 4) = 1)), if_pos rfl]
lemma hsF3 {x ξ : ℝ} : sF D 3 x ξ = phi2 D ξ := by
  unfold sF
  rw [if_neg (by decide : ¬ ((3 : Fin 4) = 0)), if_neg (by decide : ¬ ((3 : Fin 4) = 1)),
    if_neg (by decide : ¬ ((3 : Fin 4) = 2))]
lemma hsF_nonneg {j : Fin 4} {x ξ : ℝ} (h : (x, ξ) ∈ Tri) : 0 ≤ sF D j x ξ := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> tauto
  rcases hj with rfl | rfl | rfl | rfl
  · rw [hsF0 D]
    have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
    rwa [hphi1_zero D] at this
  · rw [hsF1 D]
    have hb := (hstart2_bounds D h).2
    have hs_mem := hstart2_mem D h
    have := hphi1_mono D hs_mem hx01 hb
    linarith
  · rw [hsF2 D]
    have hb := (hstart3_bounds D h).2
    have hs_mem := hstart3_mem D h
    have := hphi2_mono D hs_mem hx01 hb
    linarith
  · rw [hsF3 D]
    have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
    rwa [hphi2_zero D] at this
lemma hcharX0 {x ξ s : ℝ} : charX D 0 x ξ s = phiInv (phi1 D) (phi1 D x - phi1 D ξ + s) := rfl
lemma hcharXi0 {x ξ s : ℝ} : charXi D 0 x ξ s = phiInv (phi1 D) s := rfl
lemma hcharX1 {x ξ s : ℝ} : charX D 1 x ξ s = phiInv (phi1 D) (phi1 D (start2 D x ξ) + s) := by simp [charX]
lemma hcharXi1 {x ξ s : ℝ} : charXi D 1 x ξ s = phiInv (phi2 D) (phi2 D (start2 D x ξ) - s) := by simp [charXi]
lemma hcharX2 {x ξ s : ℝ} : charX D 2 x ξ s = phiInv (phi2 D) (phi2 D (start3 D x ξ) + s) := by simp [charX]
lemma hcharXi2 {x ξ s : ℝ} : charXi D 2 x ξ s = phiInv (phi1 D) (phi1 D (start3 D x ξ) - s) := by simp [charXi]
lemma hcharX3 {x ξ s : ℝ} : charX D 3 x ξ s = phiInv (phi2 D) (phi2 D x - phi2 D ξ + s) := by simp [charX]
lemma hcharXi3 {x ξ s : ℝ} : charXi D 3 x ξ s = phiInv (phi2 D) s := by simp [charXi]


-- confinement: for (x,xi) in Tri, s in [0, sF], char point in Tri + order
lemma hconf0 {x ξ s : ℝ} (h : (x, ξ) ∈ Tri) (hs : s ∈ Icc (0:ℝ) (sF D 0 x ξ)) :
    (charX D 0 x ξ s, charXi D 0 x ξ s) ∈ Tri ∧ charX D 0 x ξ s ≤ x ∧ charXi D 0 x ξ s ≤ ξ := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  rw [hsF0 D] at hs
  have hs0 : (0:ℝ) ≤ s := hs.1
  have hs1 : s ≤ phi1 D ξ := hs.2
  have hξ0nn : 0 ≤ phi1 D ξ := by
    have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
    rwa [hphi1_zero D] at this
  -- charXi range: s ∈ [0, phi1 1]
  have hs_mem : s ∈ phi1 D '' Icc (0:ℝ) 1 := by
    rw [hphi1_range D]
    constructor
    · rwa [hphi1_zero D]
    · have hle : phi1 D ξ ≤ phi1 D 1 := hphi1_mono D hξ01 (by norm_num) hξ01.2
      linarith
  have hXi_mem : charXi D 0 x ξ s ∈ Icc (0:ℝ) 1 := by rw [hcharXi0]; exact hphi1_inv_mem D hs_mem
  have hXi_val : phi1 D (charXi D 0 x ξ s) = s := by rw [hcharXi0]; exact hphi1_inv_val D hs_mem
  have hXi_le : charXi D 0 x ξ s ≤ ξ := by
    apply (hphi1_le_iff D hXi_mem hξ01).mp
    rw [hXi_val]; exact hs1
  -- charX range argument: phi1 x - phi1 ξ + s ∈ [phi1 ξ?..] show in [0, phi1 1] and ≤ phi1 x, ≥ s
  have harg_mem : phi1 D x - phi1 D ξ + s ∈ phi1 D '' Icc (0:ℝ) 1 := by
    rw [hphi1_range D]
    constructor
    · rw [hphi1_zero D]
      have hle : phi1 D ξ ≤ phi1 D x := hphi1_mono D hξ01 hx01 hξx
      linarith [hs0]
    · have hle : phi1 D ξ ≤ phi1 D x := hphi1_mono D hξ01 hx01 hξx
      have hle1 : phi1 D x ≤ phi1 D 1 := hphi1_mono D hx01 (by norm_num) hx01.2
      have hnnξ : 0 ≤ phi1 D ξ := hξ0nn
      linarith
  have hX_mem : charX D 0 x ξ s ∈ Icc (0:ℝ) 1 := by rw [hcharX0]; exact hphi1_inv_mem D harg_mem
  have hX_val : phi1 D (charX D 0 x ξ s) = phi1 D x - phi1 D ξ + s := by rw [hcharX0]; exact hphi1_inv_val D harg_mem
  have hX_le_x : charX D 0 x ξ s ≤ x := by
    apply (hphi1_le_iff D hX_mem hx01).mp
    rw [hX_val]
    have := hphi1_mono D hξ01 hx01 hξx
    linarith [hs1]
  have hXi_le_X : charXi D 0 x ξ s ≤ charX D 0 x ξ s := by
    apply (hphi1_le_iff D hXi_mem hX_mem).mp
    rw [hXi_val, hX_val]
    have hle : phi1 D ξ ≤ phi1 D x := hphi1_mono D hξ01 hx01 hξx
    linarith [hs0]
  refine ⟨⟨hXi_mem.1, hXi_le_X, hX_mem.2⟩, hX_le_x, hXi_le⟩
lemma hconf1 {x ξ s : ℝ} (h : (x, ξ) ∈ Tri) (hs : s ∈ Icc (0:ℝ) (sF D 1 x ξ)) :
    (charX D 1 x ξ s, charXi D 1 x ξ s) ∈ Tri ∧ charX D 1 x ξ s ≤ x ∧ ξ ≤ charXi D 1 x ξ s ∧ charXi D 1 x ξ s ≤ charX D 1 x ξ s := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  have hs2_mem := hstart2_mem D h
  have hb := hstart2_bounds D h
  rw [hsF1 D] at hs
  have hs0 : (0:ℝ) ≤ s := hs.1
  have hs1 : s ≤ phi1 D x - phi1 D (start2 D x ξ) := hs.2
  -- arguments
  have hstart2_phi2_nn : 0 ≤ phi2 D (start2 D x ξ) := by
    have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hs2_mem hs2_mem.1
    rwa [hphi2_zero D] at this
  have hargX_mem : phi1 D (start2 D x ξ) + s ∈ phi1 D '' Icc (0:ℝ) 1 := by
    rw [hphi1_range D]
    constructor
    · rw [hphi1_zero D]
      have hnn : 0 ≤ phi1 D (start2 D x ξ) := by
        have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hs2_mem hs2_mem.1
        rwa [hphi1_zero D] at this
      linarith [hs0]
    · have hle : phi1 D (start2 D x ξ) ≤ phi1 D x := hphi1_mono D hs2_mem hx01 hb.2
      have hle1 : phi1 D x ≤ phi1 D 1 := hphi1_mono D hx01 (by norm_num) hx01.2
      linarith
  have hX_mem : charX D 1 x ξ s ∈ Icc (0:ℝ) 1 := by rw [hcharX1]; exact hphi1_inv_mem D hargX_mem
  have hX_val : phi1 D (charX D 1 x ξ s) = phi1 D (start2 D x ξ) + s := by rw [hcharX1]; exact hphi1_inv_val D hargX_mem
  have hX_ge_start : start2 D x ξ ≤ charX D 1 x ξ s := by
    apply (hphi1_le_iff D hs2_mem hX_mem).mp
    rw [hX_val]; linarith [hs0]
  have hX_le_x : charX D 1 x ξ s ≤ x := by
    apply (hphi1_le_iff D hX_mem hx01).mp
    rw [hX_val]; linarith [hs1]
  -- charXi argument: phi2 start2 - s ∈ [0, phi2 1], and ≥ phi2 ξ, ≤ phi2 X
  have hval2 := hstart2_val D h
  have hargXi_mem : phi2 D (start2 D x ξ) - s ∈ phi2 D '' Icc (0:ℝ) 1 := by
    rw [hphi2_range D]
    constructor
    · rw [hphi2_zero D]
      have hle : s ≤ phi1 D x - phi1 D (start2 D x ξ) := hs1
      have hphi3s := hval2
      -- phi2 start2 = phi1 x + phi2 ξ - phi1 start2 ≥ s ? need phi1 x + phi2 ξ - phi1 start2 ≥ phi1 x - phi1 start2 since phi2 ξ ≥0; and phi2 start2 = phi1(start2)+phi2(start2)? Wait phi3 start2 = phi1 start2 + phi2 start2
      have e3 : phi3 D (start2 D x ξ) = phi1 D (start2 D x ξ) + phi2 D (start2 D x ξ) := rfl
      have hnnξ : 0 ≤ phi2 D ξ := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
        rwa [hphi2_zero D] at this
      linarith [hval2, hs1, hnnξ]
    · have hle2 : phi2 D (start2 D x ξ) ≤ phi2 D 1 := hphi2_mono D hs2_mem (by norm_num) hs2_mem.2
      linarith [hs0]
  have hXi_mem : charXi D 1 x ξ s ∈ Icc (0:ℝ) 1 := by rw [hcharXi1]; exact hphi2_inv_mem D hargXi_mem
  have hXi_val : phi2 D (charXi D 1 x ξ s) = phi2 D (start2 D x ξ) - s := by rw [hcharXi1]; exact hphi2_inv_val D hargXi_mem
  have hXi_ge_ξ : ξ ≤ charXi D 1 x ξ s := by
    apply (hphi2_le_iff D hξ01 hXi_mem).mp
    rw [hXi_val]
    have e3 : phi3 D (start2 D x ξ) = phi1 D (start2 D x ξ) + phi2 D (start2 D x ξ) := rfl
    have hnnξ : 0 ≤ phi2 D ξ := by
      have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
      rwa [hphi2_zero D] at this
    -- phi2 ξ ≤ phi2 start2 - s  iff s ≤ phi2 start2 - phi2 ξ; from hval2: phi2 start2 = phi1 x + phi2 ξ - phi1 start2, so RHS = phi1 x - phi1 start2 ≥ s
    linarith [hval2, hs1]
  have hXi_le_X : charXi D 1 x ξ s ≤ charX D 1 x ξ s := by
    -- suffices ξ ≤ X? No: need Xi ≤ X. Use phi3 comparison: phi3 Xi ≤ phi3 X ?
    -- phi3 Xi = phi1 Xi + (phi2 start2 - s); phi3 X = (phi1 start2 + s) + phi2 X
    -- Not direct. Alternative: Xi ≤ start2 ≤ X ? Is Xi ≤ start2? phi2 Xi = phi2 start2 - s ≤ phi2 start2 so Xi ≤ start2 (both in [0,1]). Then start2 ≤ X.
    have hXi_le_start : charXi D 1 x ξ s ≤ start2 D x ξ := by
      apply (hphi2_le_iff D hXi_mem hs2_mem).mp
      rw [hXi_val]; linarith [hs0]
    exact le_trans hXi_le_start hX_ge_start
  refine ⟨⟨hXi_mem.1, hXi_le_X, hX_mem.2⟩, hX_le_x, hXi_ge_ξ, hXi_le_X⟩
lemma hconf2 {x ξ s : ℝ} (h : (x, ξ) ∈ Tri) (hs : s ∈ Icc (0:ℝ) (sF D 2 x ξ)) :
    (charX D 2 x ξ s, charXi D 2 x ξ s) ∈ Tri ∧ charX D 2 x ξ s ≤ x ∧ ξ ≤ charXi D 2 x ξ s ∧ charXi D 2 x ξ s ≤ charX D 2 x ξ s := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  have hs3_mem := hstart3_mem D h
  have hb := hstart3_bounds D h
  rw [hsF2 D] at hs
  have hs0 : (0:ℝ) ≤ s := hs.1
  have hs1 : s ≤ phi2 D x - phi2 D (start3 D x ξ) := hs.2
  have hargX_mem : phi2 D (start3 D x ξ) + s ∈ phi2 D '' Icc (0:ℝ) 1 := by
    rw [hphi2_range D]
    constructor
    · rw [hphi2_zero D]
      have hnn : 0 ≤ phi2 D (start3 D x ξ) := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hs3_mem hs3_mem.1
        rwa [hphi2_zero D] at this
      linarith [hs0]
    · have hle : phi2 D (start3 D x ξ) ≤ phi2 D x := hphi2_mono D hs3_mem hx01 hb.2
      have hle1 : phi2 D x ≤ phi2 D 1 := hphi2_mono D hx01 (by norm_num) hx01.2
      linarith
  have hX_mem : charX D 2 x ξ s ∈ Icc (0:ℝ) 1 := by rw [hcharX2]; exact hphi2_inv_mem D hargX_mem
  have hX_val : phi2 D (charX D 2 x ξ s) = phi2 D (start3 D x ξ) + s := by rw [hcharX2]; exact hphi2_inv_val D hargX_mem
  have hX_ge_start : start3 D x ξ ≤ charX D 2 x ξ s := by
    apply (hphi2_le_iff D hs3_mem hX_mem).mp
    rw [hX_val]; linarith [hs0]
  have hX_le_x : charX D 2 x ξ s ≤ x := by
    apply (hphi2_le_iff D hX_mem hx01).mp
    rw [hX_val]; linarith [hs1]
  have hval3 := hstart3_val D h
  have hargXi_mem : phi1 D (start3 D x ξ) - s ∈ phi1 D '' Icc (0:ℝ) 1 := by
    rw [hphi1_range D]
    constructor
    · rw [hphi1_zero D]
      have hnnξ : 0 ≤ phi1 D ξ := by
        have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
        rwa [hphi1_zero D] at this
      have e3 : phi3 D (start3 D x ξ) = phi1 D (start3 D x ξ) + phi2 D (start3 D x ξ) := rfl
      linarith [hval3, hs1, hnnξ, e3]
    · have hle2 : phi1 D (start3 D x ξ) ≤ phi1 D 1 := hphi1_mono D hs3_mem (by norm_num) hs3_mem.2
      linarith [hs0]
  have hXi_mem : charXi D 2 x ξ s ∈ Icc (0:ℝ) 1 := by rw [hcharXi2]; exact hphi1_inv_mem D hargXi_mem
  have hXi_val : phi1 D (charXi D 2 x ξ s) = phi1 D (start3 D x ξ) - s := by rw [hcharXi2]; exact hphi1_inv_val D hargXi_mem
  have hXi_ge_ξ : ξ ≤ charXi D 2 x ξ s := by
    apply (hphi1_le_iff D hξ01 hXi_mem).mp
    rw [hXi_val]
    have e3 : phi3 D (start3 D x ξ) = phi1 D (start3 D x ξ) + phi2 D (start3 D x ξ) := rfl
    linarith [hval3, hs1, e3]
  have hXi_le_X : charXi D 2 x ξ s ≤ charX D 2 x ξ s := by
    have hXi_le_start : charXi D 2 x ξ s ≤ start3 D x ξ := by
      apply (hphi1_le_iff D hXi_mem hs3_mem).mp
      rw [hXi_val]; linarith [hs0]
    exact le_trans hXi_le_start hX_ge_start
  refine ⟨⟨hXi_mem.1, hXi_le_X, hX_mem.2⟩, hX_le_x, hXi_ge_ξ, hXi_le_X⟩
lemma hconf3 {x ξ s : ℝ} (h : (x, ξ) ∈ Tri) (hs : s ∈ Icc (0:ℝ) (sF D 3 x ξ)) :
    (charX D 3 x ξ s, charXi D 3 x ξ s) ∈ Tri ∧ charX D 3 x ξ s ≤ x ∧ charXi D 3 x ξ s ≤ ξ := by
  obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem h
  rw [hsF3 D] at hs
  have hs0 : (0:ℝ) ≤ s := hs.1
  have hs1 : s ≤ phi2 D ξ := hs.2
  have hs_mem : s ∈ phi2 D '' Icc (0:ℝ) 1 := by
    rw [hphi2_range D]
    constructor
    · rwa [hphi2_zero D]
    · have hle : phi2 D ξ ≤ phi2 D 1 := hphi2_mono D hξ01 (by norm_num) hξ01.2
      linarith
  have hXi_mem : charXi D 3 x ξ s ∈ Icc (0:ℝ) 1 := by rw [hcharXi3]; exact hphi2_inv_mem D hs_mem
  have hXi_val : phi2 D (charXi D 3 x ξ s) = s := by rw [hcharXi3]; exact hphi2_inv_val D hs_mem
  have hXi_le : charXi D 3 x ξ s ≤ ξ := by
    apply (hphi2_le_iff D hXi_mem hξ01).mp
    rw [hXi_val]; exact hs1
  have harg_mem : phi2 D x - phi2 D ξ + s ∈ phi2 D '' Icc (0:ℝ) 1 := by
    rw [hphi2_range D]
    constructor
    · rw [hphi2_zero D]
      have hle : phi2 D ξ ≤ phi2 D x := hphi2_mono D hξ01 hx01 hξx
      linarith [hs0]
    · have hle : phi2 D ξ ≤ phi2 D x := hphi2_mono D hξ01 hx01 hξx
      have hle1 : phi2 D x ≤ phi2 D 1 := hphi2_mono D hx01 (by norm_num) hx01.2
      have hnnξ : 0 ≤ phi2 D ξ := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
        rwa [hphi2_zero D] at this
      linarith
  have hX_mem : charX D 3 x ξ s ∈ Icc (0:ℝ) 1 := by rw [hcharX3]; exact hphi2_inv_mem D harg_mem
  have hX_val : phi2 D (charX D 3 x ξ s) = phi2 D x - phi2 D ξ + s := by rw [hcharX3]; exact hphi2_inv_val D harg_mem
  have hX_le_x : charX D 3 x ξ s ≤ x := by
    apply (hphi2_le_iff D hX_mem hx01).mp
    rw [hX_val]
    have := hphi2_mono D hξ01 hx01 hξx
    linarith [hs1]
  have hXi_le_X : charXi D 3 x ξ s ≤ charX D 3 x ξ s := by
    apply (hphi2_le_iff D hXi_mem hX_mem).mp
    rw [hXi_val, hX_val]
    have hle : phi2 D ξ ≤ phi2 D x := hphi2_mono D hξ01 hx01 hξx
    linarith [hs0]
  refine ⟨⟨hXi_mem.1, hXi_le_X, hX_mem.2⟩, hX_le_x, hXi_le⟩


-- continuity of sF on Tri, and of start2/start3
lemma hstart2_cont : ContinuousOn (fun p : ℝ × ℝ => start2 D p.1 p.2) Tri := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => phi1 D p.1 + phi2 D p.2) Tri := by
    apply ContinuousOn.add
    · exact (hphi1cont D).comp continuousOn_fst (fun p hp => (hTri_mem hp).2.1)
    · exact (hphi2cont D).comp continuousOn_snd (fun p hp => (hTri_mem hp).1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => phiInv (phi3 D) (phi1 D p.1 + phi2 D p.2)) Tri := by
    apply ContinuousOn.comp (hphi3_inv_cont D) h1
    intro p hp
    obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem hp
    rw [hphi3_range D]
    constructor
    · rw [hphi3_zero D]
      have ha : 0 ≤ phi1 D p.1 := by
        have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hx01 hx01.1
        rwa [hphi1_zero D] at this
      have hb : 0 ≤ phi2 D p.2 := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
        rwa [hphi2_zero D] at this
      linarith
    · have e3 : phi3 D 1 = phi1 D 1 + phi2 D 1 := rfl
      rw [e3]
      have ha : phi1 D p.1 ≤ phi1 D 1 := hphi1_mono D hx01 (by norm_num) hx01.2
      have hb : phi2 D p.2 ≤ phi2 D 1 := hphi2_mono D hξ01 (by norm_num) hξ01.2
      linarith
  have he : (fun p : ℝ × ℝ => start2 D p.1 p.2) = (fun p : ℝ × ℝ => phiInv (phi3 D) (phi1 D p.1 + phi2 D p.2)) := rfl
  rw [he]; exact h2
lemma hstart3_cont : ContinuousOn (fun p : ℝ × ℝ => start3 D p.1 p.2) Tri := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => phi2 D p.1 + phi1 D p.2) Tri := by
    apply ContinuousOn.add
    · exact (hphi2cont D).comp continuousOn_fst (fun p hp => (hTri_mem hp).2.1)
    · exact (hphi1cont D).comp continuousOn_snd (fun p hp => (hTri_mem hp).1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => phiInv (phi3 D) (phi2 D p.1 + phi1 D p.2)) Tri := by
    apply ContinuousOn.comp (hphi3_inv_cont D) h1
    intro p hp
    obtain ⟨hξ01, hx01, hξx⟩ := hTri_mem hp
    rw [hphi3_range D]
    constructor
    · rw [hphi3_zero D]
      have ha : 0 ≤ phi2 D p.1 := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hx01 hx01.1
        rwa [hphi2_zero D] at this
      have hb : 0 ≤ phi1 D p.2 := by
        have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01 hξ01.1
        rwa [hphi1_zero D] at this
      linarith
    · have e3 : phi3 D 1 = phi1 D 1 + phi2 D 1 := rfl
      rw [e3]
      have ha : phi2 D p.1 ≤ phi2 D 1 := hphi2_mono D hx01 (by norm_num) hx01.2
      have hb : phi1 D p.2 ≤ phi1 D 1 := hphi1_mono D hξ01 (by norm_num) hξ01.2
      linarith
  have he : (fun p : ℝ × ℝ => start3 D p.1 p.2) = (fun p : ℝ × ℝ => phiInv (phi3 D) (phi2 D p.1 + phi1 D p.2)) := rfl
  rw [he]; exact h2
lemma hsF_cont : ∀ j : Fin 4, ContinuousOn (fun p : ℝ × ℝ => sF D j p.1 p.2) Tri := by
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> tauto
  have hphi1p : ContinuousOn (fun p : ℝ × ℝ => phi1 D p.1) Tri :=
    (hphi1cont D).comp continuousOn_fst (fun p hp => (hTri_mem hp).2.1)
  have hphi2p : ContinuousOn (fun p : ℝ × ℝ => phi2 D p.1) Tri :=
    (hphi2cont D).comp continuousOn_fst (fun p hp => (hTri_mem hp).2.1)
  have hphi1snd : ContinuousOn (fun p : ℝ × ℝ => phi1 D p.2) Tri :=
    (hphi1cont D).comp continuousOn_snd (fun p hp => (hTri_mem hp).1)
  have hphi2snd : ContinuousOn (fun p : ℝ × ℝ => phi2 D p.2) Tri :=
    (hphi2cont D).comp continuousOn_snd (fun p hp => (hTri_mem hp).1)
  have hphi1s2 : ContinuousOn (fun p : ℝ × ℝ => phi1 D (start2 D p.1 p.2)) Tri :=
    (hphi1cont D).comp (hstart2_cont D) (fun p hp => hstart2_mem D hp)
  have hphi2s3 : ContinuousOn (fun p : ℝ × ℝ => phi2 D (start3 D p.1 p.2)) Tri :=
    (hphi2cont D).comp (hstart3_cont D) (fun p hp => hstart3_mem D hp)
  rcases hj with rfl | rfl | rfl | rfl
  · have he : (fun p : ℝ × ℝ => sF D 0 p.1 p.2) = (fun p : ℝ × ℝ => phi1 D p.2) := by
      funext p; rw [hsF0 D]
    rw [he]; exact hphi1snd
  · have he : (fun p : ℝ × ℝ => sF D 1 p.1 p.2) = (fun p : ℝ × ℝ => phi1 D p.1 - phi1 D (start2 D p.1 p.2)) := by
      funext p; rw [hsF1 D]
    rw [he]
    exact hphi1p.sub hphi1s2
  · have he : (fun p : ℝ × ℝ => sF D 2 p.1 p.2) = (fun p : ℝ × ℝ => phi2 D p.1 - phi2 D (start3 D p.1 p.2)) := by
      funext p; rw [hsF2 D]
    rw [he]
    exact hphi2p.sub hphi2s3
  · have he : (fun p : ℝ × ℝ => sF D 3 p.1 p.2) = (fun p : ℝ × ℝ => phi2 D p.2) := by
      funext p; rw [hsF3 D]
    rw [he]; exact hphi2snd


lemma hcharX_cont : ∀ j : Fin 4, ContinuousOn (fun p : (ℝ × ℝ) × ℝ => charX D j p.1.1 p.1.2 p.2) (CharDomain D j) := by
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> tauto
  -- base continuousOn helpers on CharDomain
  have hdom : ∀ p ∈ CharDomain D j, p.1 ∈ Tri ∧ p.2 ∈ Icc (0:ℝ) (sF D j p.1.1 p.1.2) := fun p hp => hp
  have hx01 : ∀ p ∈ CharDomain D j, p.1.1 ∈ Icc (0:ℝ) 1 := fun p hp => (hTri_mem (hdom p hp).1).2.1
  have hξ01 : ∀ p ∈ CharDomain D j, p.1.2 ∈ Icc (0:ℝ) 1 := fun p hp => (hTri_mem (hdom p hp).1).1
  have hfst : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => p.1.1) (CharDomain D j) := continuousOn_fst.fst
  have hsnd1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => p.1.2) (CharDomain D j) := continuousOn_fst.snd
  have hsnd : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => p.2) (CharDomain D j) := continuousOn_snd
  have hphi1x : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi1 D p.1.1) (CharDomain D j) :=
    (hphi1cont D).comp hfst hx01
  have hphi1ξ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi1 D p.1.2) (CharDomain D j) :=
    (hphi1cont D).comp hsnd1 hξ01
  have hphi2x : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi2 D p.1.1) (CharDomain D j) :=
    (hphi2cont D).comp hfst hx01
  have hphi2ξ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi2 D p.1.2) (CharDomain D j) :=
    (hphi2cont D).comp hsnd1 hξ01
  have hstart2c : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => start2 D p.1.1 p.1.2) (CharDomain D j) := by
    apply ContinuousOn.comp (hstart2_cont D) continuousOn_fst
    intro p hp; exact (hdom p hp).1
  have hstart3c : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => start3 D p.1.1 p.1.2) (CharDomain D j) := by
    apply ContinuousOn.comp (hstart3_cont D) continuousOn_fst
    intro p hp; exact (hdom p hp).1
  have hphi1s2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi1 D (start2 D p.1.1 p.1.2)) (CharDomain D j) :=
    (hphi1cont D).comp hstart2c (fun p hp => hstart2_mem D (hdom p hp).1)
  have hphi2s2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi2 D (start2 D p.1.1 p.1.2)) (CharDomain D j) :=
    (hphi2cont D).comp hstart2c (fun p hp => hstart2_mem D (hdom p hp).1)
  have hphi1s3 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi1 D (start3 D p.1.1 p.1.2)) (CharDomain D j) :=
    (hphi1cont D).comp hstart3c (fun p hp => hstart3_mem D (hdom p hp).1)
  have hphi2s3 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi2 D (start3 D p.1.1 p.1.2)) (CharDomain D j) :=
    (hphi2cont D).comp hstart3c (fun p hp => hstart3_mem D (hdom p hp).1)
  rcases hj with rfl | rfl | rfl | rfl
  · -- j=0: arg = phi1 x - phi1 ξ + s, in phi1 '' [0,1]
    have harg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi1 D p.1.1 - phi1 D p.1.2 + p.2) (CharDomain D 0) :=
      (hphi1x.sub hphi1ξ).add hsnd
    have hcomp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phiInv (phi1 D) (phi1 D p.1.1 - phi1 D p.1.2 + p.2)) (CharDomain D 0) := by
      apply ContinuousOn.comp (hphi1_inv_cont D) harg
      intro p hp
      obtain ⟨htri, hs⟩ := hdom p hp
      rw [hphi1_range D]
      obtain ⟨hξ01', hx01', hξx⟩ := hTri_mem htri
      rw [hsF0 D] at hs
      constructor
      · rw [hphi1_zero D]
        have hle : phi1 D p.1.2 ≤ phi1 D p.1.1 := hphi1_mono D hξ01' hx01' hξx
        linarith [hs.1]
      · have hle : phi1 D p.1.2 ≤ phi1 D p.1.1 := hphi1_mono D hξ01' hx01' hξx
        have hle1 : phi1 D p.1.1 ≤ phi1 D 1 := hphi1_mono D hx01' (by norm_num) hx01'.2
        linarith [hs.2]
    have he : (fun p : (ℝ × ℝ) × ℝ => charX D 0 p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => phiInv (phi1 D) (phi1 D p.1.1 - phi1 D p.1.2 + p.2)) := by
      funext p; rw [hcharX0]
    rw [he]; exact hcomp
  · have harg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi1 D (start2 D p.1.1 p.1.2) + p.2) (CharDomain D 1) :=
      hphi1s2.add hsnd
    have hcomp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phiInv (phi1 D) (phi1 D (start2 D p.1.1 p.1.2) + p.2)) (CharDomain D 1) := by
      apply ContinuousOn.comp (hphi1_inv_cont D) harg
      intro p hp
      obtain ⟨htri, hs⟩ := hdom p hp
      obtain ⟨hξ01', hx01', hξx⟩ := hTri_mem htri
      rw [hsF1 D] at hs
      have hb := hstart2_bounds D htri
      rw [hphi1_range D]
      constructor
      · rw [hphi1_zero D]
        have hnn : 0 ≤ phi1 D (start2 D p.1.1 p.1.2) := by
          have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) (hstart2_mem D htri) (hstart2_mem D htri).1
          rwa [hphi1_zero D] at this
        linarith [hs.1]
      · have hle : phi1 D (start2 D p.1.1 p.1.2) ≤ phi1 D p.1.1 := hphi1_mono D (hstart2_mem D htri) hx01' hb.2
        have hle1 : phi1 D p.1.1 ≤ phi1 D 1 := hphi1_mono D hx01' (by norm_num) hx01'.2
        linarith [hs.2]
    have he : (fun p : (ℝ × ℝ) × ℝ => charX D 1 p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => phiInv (phi1 D) (phi1 D (start2 D p.1.1 p.1.2) + p.2)) := by
      funext p; rw [hcharX1]
    rw [he]; exact hcomp
  · have harg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi2 D (start3 D p.1.1 p.1.2) + p.2) (CharDomain D 2) :=
      hphi2s3.add hsnd
    have hcomp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phiInv (phi2 D) (phi2 D (start3 D p.1.1 p.1.2) + p.2)) (CharDomain D 2) := by
      apply ContinuousOn.comp (hphi2_inv_cont D) harg
      intro p hp
      obtain ⟨htri, hs⟩ := hdom p hp
      obtain ⟨hξ01', hx01', hξx⟩ := hTri_mem htri
      rw [hsF2 D] at hs
      have hb := hstart3_bounds D htri
      rw [hphi2_range D]
      constructor
      · rw [hphi2_zero D]
        have hnn : 0 ≤ phi2 D (start3 D p.1.1 p.1.2) := by
          have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) (hstart3_mem D htri) (hstart3_mem D htri).1
          rwa [hphi2_zero D] at this
        linarith [hs.1]
      · have hle : phi2 D (start3 D p.1.1 p.1.2) ≤ phi2 D p.1.1 := hphi2_mono D (hstart3_mem D htri) hx01' hb.2
        have hle1 : phi2 D p.1.1 ≤ phi2 D 1 := hphi2_mono D hx01' (by norm_num) hx01'.2
        linarith [hs.2]
    have he : (fun p : (ℝ × ℝ) × ℝ => charX D 2 p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => phiInv (phi2 D) (phi2 D (start3 D p.1.1 p.1.2) + p.2)) := by
      funext p; rw [hcharX2]
    rw [he]; exact hcomp
  · have harg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi2 D p.1.1 - phi2 D p.1.2 + p.2) (CharDomain D 3) :=
      (hphi2x.sub hphi2ξ).add hsnd
    have hcomp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phiInv (phi2 D) (phi2 D p.1.1 - phi2 D p.1.2 + p.2)) (CharDomain D 3) := by
      apply ContinuousOn.comp (hphi2_inv_cont D) harg
      intro p hp
      obtain ⟨htri, hs⟩ := hdom p hp
      obtain ⟨hξ01', hx01', hξx⟩ := hTri_mem htri
      rw [hsF3 D] at hs
      rw [hphi2_range D]
      constructor
      · rw [hphi2_zero D]
        have hle : phi2 D p.1.2 ≤ phi2 D p.1.1 := hphi2_mono D hξ01' hx01' hξx
        linarith [hs.1]
      · have hle : phi2 D p.1.2 ≤ phi2 D p.1.1 := hphi2_mono D hξ01' hx01' hξx
        have hle1 : phi2 D p.1.1 ≤ phi2 D 1 := hphi2_mono D hx01' (by norm_num) hx01'.2
        linarith [hs.2]
    have he : (fun p : (ℝ × ℝ) × ℝ => charX D 3 p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => phiInv (phi2 D) (phi2 D p.1.1 - phi2 D p.1.2 + p.2)) := by
      funext p; rw [hcharX3]
    rw [he]; exact hcomp
lemma hcharXi_cont : ∀ j : Fin 4, ContinuousOn (fun p : (ℝ × ℝ) × ℝ => charXi D j p.1.1 p.1.2 p.2) (CharDomain D j) := by
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> tauto
  have hdom : ∀ p ∈ CharDomain D j, p.1 ∈ Tri ∧ p.2 ∈ Icc (0:ℝ) (sF D j p.1.1 p.1.2) := fun p hp => hp
  have hx01 : ∀ p ∈ CharDomain D j, p.1.1 ∈ Icc (0:ℝ) 1 := fun p hp => (hTri_mem (hdom p hp).1).2.1
  have hξ01 : ∀ p ∈ CharDomain D j, p.1.2 ∈ Icc (0:ℝ) 1 := fun p hp => (hTri_mem (hdom p hp).1).1
  have hsnd : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => p.2) (CharDomain D j) := continuousOn_snd
  have hstart2c : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => start2 D p.1.1 p.1.2) (CharDomain D j) := by
    apply ContinuousOn.comp (hstart2_cont D) continuousOn_fst
    intro p hp; exact (hdom p hp).1
  have hstart3c : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => start3 D p.1.1 p.1.2) (CharDomain D j) := by
    apply ContinuousOn.comp (hstart3_cont D) continuousOn_fst
    intro p hp; exact (hdom p hp).1
  have hphi1s2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi1 D (start2 D p.1.1 p.1.2)) (CharDomain D j) :=
    (hphi1cont D).comp hstart2c (fun p hp => hstart2_mem D (hdom p hp).1)
  have hphi2s2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi2 D (start2 D p.1.1 p.1.2)) (CharDomain D j) :=
    (hphi2cont D).comp hstart2c (fun p hp => hstart2_mem D (hdom p hp).1)
  have hphi1s3 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi1 D (start3 D p.1.1 p.1.2)) (CharDomain D j) :=
    (hphi1cont D).comp hstart3c (fun p hp => hstart3_mem D (hdom p hp).1)
  have hphi2s3 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi2 D (start3 D p.1.1 p.1.2)) (CharDomain D j) :=
    (hphi2cont D).comp hstart3c (fun p hp => hstart3_mem D (hdom p hp).1)
  rcases hj with rfl | rfl | rfl | rfl
  · have hcomp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phiInv (phi1 D) p.2) (CharDomain D 0) := by
      apply ContinuousOn.comp (hphi1_inv_cont D) hsnd
      intro p hp
      obtain ⟨htri, hs⟩ := hdom p hp
      obtain ⟨hξ01', hx01', hξx⟩ := hTri_mem htri
      rw [hsF0 D] at hs
      rw [hphi1_range D]
      constructor
      · rw [hphi1_zero D]; exact hs.1
      · have hle : phi1 D p.1.2 ≤ phi1 D 1 := hphi1_mono D hξ01' (by norm_num) hξ01'.2
        linarith [hs.2]
    have he : (fun p : (ℝ × ℝ) × ℝ => charXi D 0 p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => phiInv (phi1 D) p.2) := by
      funext p; rw [hcharXi0]
    rw [he]; exact hcomp
  · have harg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi2 D (start2 D p.1.1 p.1.2) - p.2) (CharDomain D 1) :=
      hphi2s2.sub hsnd
    have hcomp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phiInv (phi2 D) (phi2 D (start2 D p.1.1 p.1.2) - p.2)) (CharDomain D 1) := by
      apply ContinuousOn.comp (hphi2_inv_cont D) harg
      intro p hp
      obtain ⟨htri, hs⟩ := hdom p hp
      obtain ⟨hξ01', hx01', hξx⟩ := hTri_mem htri
      rw [hsF1 D] at hs
      have hval2 := hstart2_val D htri
      have e3 : phi3 D (start2 D p.1.1 p.1.2) = phi1 D (start2 D p.1.1 p.1.2) + phi2 D (start2 D p.1.1 p.1.2) := rfl
      have hnnξ : 0 ≤ phi2 D p.1.2 := by
        have := hphi2_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01' hξ01'.1
        rwa [hphi2_zero D] at this
      rw [hphi2_range D]
      constructor
      · rw [hphi2_zero D]; linarith [hval2, hs.2, hnnξ, e3]
      · have hle2 : phi2 D (start2 D p.1.1 p.1.2) ≤ phi2 D 1 := hphi2_mono D (hstart2_mem D htri) (by norm_num) (hstart2_mem D htri).2
        linarith [hs.1]
    have he : (fun p : (ℝ × ℝ) × ℝ => charXi D 1 p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => phiInv (phi2 D) (phi2 D (start2 D p.1.1 p.1.2) - p.2)) := by
      funext p; rw [hcharXi1]
    rw [he]; exact hcomp
  · have harg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phi1 D (start3 D p.1.1 p.1.2) - p.2) (CharDomain D 2) :=
      hphi1s3.sub hsnd
    have hcomp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phiInv (phi1 D) (phi1 D (start3 D p.1.1 p.1.2) - p.2)) (CharDomain D 2) := by
      apply ContinuousOn.comp (hphi1_inv_cont D) harg
      intro p hp
      obtain ⟨htri, hs⟩ := hdom p hp
      obtain ⟨hξ01', hx01', hξx⟩ := hTri_mem htri
      rw [hsF2 D] at hs
      have hval3 := hstart3_val D htri
      have e3 : phi3 D (start3 D p.1.1 p.1.2) = phi1 D (start3 D p.1.1 p.1.2) + phi2 D (start3 D p.1.1 p.1.2) := rfl
      have hnnξ : 0 ≤ phi1 D p.1.2 := by
        have := hphi1_mono D (by norm_num : (0:ℝ) ∈ Icc 0 1) hξ01' hξ01'.1
        rwa [hphi1_zero D] at this
      rw [hphi1_range D]
      constructor
      · rw [hphi1_zero D]; linarith [hval3, hs.2, hnnξ, e3]
      · have hle2 : phi1 D (start3 D p.1.1 p.1.2) ≤ phi1 D 1 := hphi1_mono D (hstart3_mem D htri) (by norm_num) (hstart3_mem D htri).2
        linarith [hs.1]
    have he : (fun p : (ℝ × ℝ) × ℝ => charXi D 2 p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => phiInv (phi1 D) (phi1 D (start3 D p.1.1 p.1.2) - p.2)) := by
      funext p; rw [hcharXi2]
    rw [he]; exact hcomp
  · have hcomp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => phiInv (phi2 D) p.2) (CharDomain D 3) := by
      apply ContinuousOn.comp (hphi2_inv_cont D) hsnd
      intro p hp
      obtain ⟨htri, hs⟩ := hdom p hp
      obtain ⟨hξ01', hx01', hξx⟩ := hTri_mem htri
      rw [hsF3 D] at hs
      rw [hphi2_range D]
      constructor
      · rw [hphi2_zero D]; exact hs.1
      · have hle : phi2 D p.1.2 ≤ phi2 D 1 := hphi2_mono D hξ01' (by norm_num) hξ01'.2
        linarith [hs.2]
    have he : (fun p : (ℝ × ℝ) × ℝ => charXi D 3 p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => phiInv (phi2 D) p.2) := by
      funext p; rw [hcharXi3]
    rw [he]; exact hcomp


theorem lemma_A_3 (D : GoursatData) :
    (∀ j : Fin 4, ContinuousOn (fun p : ℝ × ℝ => sF D j p.1 p.2) Tri) ∧
    (∀ j : Fin 4, ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ => charX D j p.1.1 p.1.2 p.2) (CharDomain D j)) ∧
    (∀ j : Fin 4, ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ => charXi D j p.1.1 p.1.2 p.2) (CharDomain D j)) ∧
    (∀ j : Fin 4, ∀ x ξ : ℝ, (x, ξ) ∈ Tri →
      0 ≤ sF D j x ξ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (sF D j x ξ),
        (charX D j x ξ s, charXi D j x ξ s) ∈ Tri ∧
        charX D j x ξ s ≤ x ∧
        ((j = 0 ∨ j = 3) → charXi D j x ξ s ≤ ξ) ∧
        ((j = 1 ∨ j = 2) → ξ ≤ charXi D j x ξ s)) := by
  refine ⟨hsF_cont D, hcharX_cont D, hcharXi_cont D, ?_⟩
  intro j x ξ h
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> tauto
  refine ⟨hsF_nonneg D h, ?_⟩
  intro s hs
  rcases hj with rfl | rfl | rfl | rfl
  · have hc := hconf0 D h hs
    exact ⟨hc.1, hc.2.1, fun _ => hc.2.2, fun hj' => by
      rcases hj' with hj' | hj' <;> simp_all⟩
  · have hc := hconf1 D h hs
    exact ⟨hc.1, hc.2.1, fun hj' => by
      rcases hj' with hj' | hj' <;> simp_all, fun _ => hc.2.2.1⟩
  · have hc := hconf2 D h hs
    exact ⟨hc.1, hc.2.1, fun hj' => by
      rcases hj' with hj' | hj' <;> simp_all, fun _ => hc.2.2.1⟩
  · have hc := hconf3 D h hs
    exact ⟨hc.1, hc.2.1, fun _ => hc.2.2, fun hj' => by
      rcases hj' with hj' | hj' <;> simp_all⟩

end
end HyperbolicBackstepping.Kernel

theorem solution (D : HyperbolicBackstepping.Kernel.GoursatData) :
    (∀ j : Fin 4, ContinuousOn (fun p : ℝ × ℝ => HyperbolicBackstepping.Kernel.sF D j p.1 p.2) HyperbolicBackstepping.Kernel.Tri) ∧
    (∀ j : Fin 4, ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ => HyperbolicBackstepping.Kernel.charX D j p.1.1 p.1.2 p.2) (HyperbolicBackstepping.Kernel.CharDomain D j)) ∧
    (∀ j : Fin 4, ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ => HyperbolicBackstepping.Kernel.charXi D j p.1.1 p.1.2 p.2) (HyperbolicBackstepping.Kernel.CharDomain D j)) ∧
    (∀ j : Fin 4, ∀ x ξ : ℝ, (x, ξ) ∈ HyperbolicBackstepping.Kernel.Tri →
      0 ≤ HyperbolicBackstepping.Kernel.sF D j x ξ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (HyperbolicBackstepping.Kernel.sF D j x ξ),
        (HyperbolicBackstepping.Kernel.charX D j x ξ s, HyperbolicBackstepping.Kernel.charXi D j x ξ s) ∈ HyperbolicBackstepping.Kernel.Tri ∧
        HyperbolicBackstepping.Kernel.charX D j x ξ s ≤ x ∧
        ((j = 0 ∨ j = 3) → HyperbolicBackstepping.Kernel.charXi D j x ξ s ≤ ξ) ∧
        ((j = 1 ∨ j = 2) → ξ ≤ HyperbolicBackstepping.Kernel.charXi D j x ξ s)) :=
  HyperbolicBackstepping.Kernel.lemma_A_3 D
