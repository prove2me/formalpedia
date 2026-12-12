-- Prove2me | solution 1 for FiniteEnergyPlane.exists_countable_close_cover_puncturedDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T17:15:26.774688+00:00
-- url     : https://prove2.me/submissions/34b51ea5-cf1b-4a48-b4cd-a2a0417883e3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_1d.hex_8b.Thm_FiniteEnergyPlane_exists_countable_subset_forall_mem_of_secondCountable
import Theorems.hex_50.hex_14.Thm_FiniteEnergyPlane_exists_equiv_dist_lt_of_card_eq
import Theorems.hex_b7.hex_08.Thm_FiniteEnergyPlane_exists_pos_dist_lt_of_dist_lt_of_isCompact
import Theorems.hex_ee.hex_9b.Thm_FiniteEnergyPlane_exists_continuousOn_endExtension_of_isNondegenerateEnd
import Theorems.hex_48.hex_4e.Thm_FiniteEnergyPlane_exists_pos_le_abs_sub_period
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.MetricSpace.Thickening



namespace FiniteEnergyPlane

open Metric Set TopologicalSpace
open scoped Real

/-- A compact set as an element of `Compacts`, or `⊥` if the set is not compact. -/
noncomputable def n15mk {α : Type*} [TopologicalSpace α] (S : Set α) : Compacts α :=
  open Classical in if h : IsCompact S then ⟨S, h⟩ else ⊥

theorem n15mk_coe {α : Type*} [TopologicalSpace α] {S : Set α} (h : IsCompact S) :
    ((n15mk S : Compacts α) : Set α) = S := by
  unfold n15mk; rw [dif_pos h]; rfl

/-- A finite family of positive thresholds has a common positive threshold. -/
theorem n15_finset_uniform {α : Type*} (A : Finset α) (P : ℝ → α → Prop)
    (hmono : ∀ a δ δ', 0 < δ' → δ' ≤ δ → P δ a → P δ' a) (h : ∀ a ∈ A, ∃ δ > 0, P δ a) :
    ∃ δ > 0, ∀ a ∈ A, P δ a := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a A ha ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨δ₂, hδ₂, h₂⟩ := h a (Finset.mem_insert_self a A)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hmono _ _ _ (lt_min hδ₁ hδ₂) (min_le_right _ _) h₂
    · exact hmono _ _ _ (lt_min hδ₁ hδ₂) (min_le_left _ _) (h₁ x hx)

/-- A safe radius around the punctures of a finite subset of the open unit disk. -/
theorem n15_exists_radius (Γ : Finset ℂ) (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) :
    ∃ R : ℝ, 0 < R ∧ (∀ z ∈ Γ, ‖z‖ + 4 * R ≤ 1) ∧
      ∀ z ∈ Γ, ∀ w ∈ Γ, z ≠ w → 4 * R ≤ dist z w := by
  classical
  have h1 : ∀ z ∈ Γ, ∃ δ > 0, ‖z‖ + 4 * δ ≤ 1 ∧ ∀ w ∈ Γ, z ≠ w → 4 * δ ≤ dist z w := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hΓ hz
    obtain ⟨δ', hδ', h'⟩ := n15_finset_uniform (Γ.erase z)
      (fun δ w => 4 * δ ≤ dist z w) (fun w δ δ' _ hle h => by linarith)
      (fun w hw => ⟨dist z w / 4, by
        have : z ≠ w := (Finset.ne_of_mem_erase hw).symm
        have := dist_pos.2 this; positivity, by linarith⟩)
    refine ⟨min δ' ((1 - ‖z‖) / 4), lt_min hδ' (by linarith), by
      have := min_le_right δ' ((1 - ‖z‖) / 4); linarith, fun w hw hzw => ?_⟩
    have := h' w (Finset.mem_erase.2 ⟨hzw.symm, hw⟩)
    have := min_le_left δ' ((1 - ‖z‖) / 4); linarith
  obtain ⟨R, hR, hR'⟩ := n15_finset_uniform Γ
    (fun δ z => ‖z‖ + 4 * δ ≤ 1 ∧ ∀ w ∈ Γ, z ≠ w → 4 * δ ≤ dist z w)
    (fun z δ δ' _ hle h => ⟨by linarith [h.1], fun w hw hzw => by linarith [h.2 w hw hzw]⟩) h1
  exact ⟨R, hR, fun z hz => (hR' z hz).1, fun z hz w hw hzw => (hR' z hz).2 w hw hzw⟩

theorem n15_cwLoop_fract (z : ℂ) (ρ t : ℝ) : cwLoop z ρ t = cwLoop z ρ (Int.fract t) := by
  unfold cwLoop
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-⌊t⌋, ?_⟩
  have ht : t = Int.fract t + ⌊t⌋ := (Int.fract_add_floor t).symm
  conv_lhs => rw [ht]
  push_cast
  ring

theorem n15_dist_shift {n : ℕ} (a a' L : ℝ) (w w' : V n) :
    dist ((a + L, w) : ℝ × V n) (a' + L, w') = dist ((a, w) : ℝ × V n) (a', w') := by
  simp only [Prod.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]

theorem exists_countable_close_cover_puncturedDisk_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    {Λ : Type} [NormedAddCommGroup Λ] [TopologicalSpace.SeparableSpace Λ]
    (B : Set (Λ × Finset ℂ × (ℂ → V n)))
    (hB : ∀ b ∈ B, (b.2.1 : Set ℂ) ⊆ ball 0 1 ∧ ContinuousOn b.2.2 (closedBall 0 1 \ b.2.1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ b.2.1, b.2.2 z ≠ 0) ∧
      ∀ z ∈ b.2.1, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H b.2.2 (cylEndAt z) Q (-1))
    (ε : Λ × Finset ℂ × (ℂ → V n) → ℝ) (hε : ∀ b ∈ B, 0 < ε b) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, ∃ η : ℝ, 0 < η ∧ η ≤ ε s ∧
      ‖b.1 - s.1‖ < η ∧
      (∃ σ : b.2.1 ≃ s.2.1, (∀ z : b.2.1, dist (z : ℂ) (σ z : ℂ) < η) ∧
        ∀ z : b.2.1, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
          dist (aCoord H (b.2.2 (cylEndAt z τ t)), proj H (b.2.2 (cylEndAt z τ t)))
            (aCoord H (s.2.2 (cylEndAt (σ z) τ t)), proj H (s.2.2 (cylEndAt (σ z) τ t))) < η) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ b.2.1 ∪ s.2.1, η ≤ dist z w) →
        dist (aCoord H (b.2.2 z), proj H (b.2.2 z)) (aCoord H (s.2.2 z), proj H (s.2.2 z)) < η := by
  classical
  -- continuity of `y ↦ (aCoord y, proj y)` off the origin
  have hφc : ∀ y : V n, y ≠ 0 → ContinuousAt (fun y => (aCoord H y, proj H y)) y := fun y hy =>
    (contDiffAt_aCoord_proj H hH y hy).1.continuousAt.prodMk
      (contDiffAt_aCoord_proj H hH y hy).2.continuousAt
  obtain ⟨γ, hγ, hgap⟩ := exists_pos_le_abs_sub_period H hH C hQ
  -- a safe radius for every disk
  have hRex : ∀ b ∈ B, ∃ R : ℝ, 0 < R ∧ (∀ z ∈ b.2.1, ‖z‖ + 4 * R ≤ 1) ∧
      ∀ z ∈ b.2.1, ∀ w ∈ b.2.1, z ≠ w → 4 * R ≤ dist z w :=
    fun b hb => n15_exists_radius b.2.1 (hB b hb).1
  choose! R hRpos hRdisk hRsep using hRex
  -- the punctured disk of radius `R b` about a puncture avoids the other punctures
  have hsub : ∀ b ∈ B, ∀ z ∈ b.2.1, closedBall z (R b) \ {z} ⊆ closedBall 0 1 \ b.2.1 := by
    intro b hb z hz w hw
    have hwz : dist w z ≤ R b := hw.1
    have hRb := hRpos b hb
    refine ⟨?_, fun hwΓ => ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_norm_add_norm_sub' w z
      have := hRdisk b hb z hz
      rw [dist_eq_norm] at hwz
      linarith
    · have := hRsep b hb w hwΓ z hz (fun h => hw.2 h)
      linarith
  -- end data: a period and a continuous extension
  have hEex : ∀ b ∈ B, ∀ z ∈ b.2.1, ∃ T : ℝ, (∃ Q : ReebOrbit H, Q.T = T ∧ Q.T ≤ C) ∧
      ∃ g : ℝ × ℝ → ℝ × V n, ContinuousOn g (Icc 0 (R b) ×ˢ univ) ∧
        ∀ ρ ∈ Ioc 0 (R b), ∀ t : ℝ, g (ρ, t) =
          (aCoord H (b.2.2 (cwLoop z ρ t)) + (-1) * T * Real.log ρ / (2 * π),
            proj H (b.2.2 (cwLoop z ρ t))) := by
    intro b hb z hz
    obtain ⟨Q, hQC, hend⟩ := (hB b hb).2.2.2 z hz
    obtain ⟨g, hg, hgeq⟩ := exists_continuousOn_endExtension_of_isNondegenerateEnd H hH b.2.2 z
      (hRpos b hb) (((hB b hb).2.1).mono (hsub b hb z hz))
      (fun w hw => (hB b hb).2.2.1 w (hsub b hb z hz hw)) Q (-1) hend
    exact ⟨Q.T, ⟨Q, rfl, hQC⟩, g, hg, hgeq⟩
  choose! T hTper g hgc hgeq using hEex
  -- far domains and graphs
  let D : (Λ × Finset ℂ × (ℂ → V n)) → ℕ → Set ℂ := fun b k =>
    closedBall 0 1 ∩ {z | ∀ w ∈ b.2.1, 1 / ((k : ℝ) + 1) ≤ dist z w}
  let Gi : (Λ × Finset ℂ × (ℂ → V n)) → ℕ → Set (ℂ × (ℝ × V n)) := fun b k =>
    (fun z => (z, (aCoord H (b.2.2 z), proj H (b.2.2 z)))) '' D b k
  let Ge : (Λ × Finset ℂ × (ℂ → V n)) → Set (ℂ × ℝ × (ℝ × ℝ) × (ℝ × V n)) := fun b =>
    ⋃ z ∈ b.2.1, (fun p : ℝ × ℝ => (z, T b z, p, g b z p)) '' (Icc 0 (R b) ×ˢ Icc 0 1)
  have hDcpt : ∀ b k, IsCompact (D b k) := by
    intro b k
    refine (isCompact_closedBall 0 1).inter_right ?_
    have : {z : ℂ | ∀ w ∈ b.2.1, 1 / ((k : ℝ) + 1) ≤ dist z w} =
        ⋂ w ∈ b.2.1, {z : ℂ | 1 / ((k : ℝ) + 1) ≤ dist z w} := by ext; simp
    rw [this]
    exact isClosed_biInter fun w _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hDsub : ∀ b k, D b k ⊆ closedBall 0 1 \ b.2.1 := by
    intro b k z hz
    refine ⟨hz.1, fun hzΓ => ?_⟩
    have := hz.2 z hzΓ
    rw [dist_self] at this
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hφuc : ∀ b ∈ B, ∀ k, ContinuousOn (fun z => (aCoord H (b.2.2 z), proj H (b.2.2 z))) (D b k) := by
    intro b hb k z hz
    exact (hφc _ ((hB b hb).2.2.1 z (hDsub b k hz))).comp_continuousWithinAt
      (((hB b hb).2.1 z (hDsub b k hz)).mono (hDsub b k))
  have hGicpt : ∀ b ∈ B, ∀ k, IsCompact (Gi b k) := fun b hb k =>
    (hDcpt b k).image_of_continuousOn (continuousOn_id.prodMk (hφuc b hb k))
  have hGecpt : ∀ b ∈ B, IsCompact (Ge b) := by
    intro b hb
    refine b.2.1.isCompact_biUnion fun z hz => ?_
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
    refine continuousOn_const.prodMk (continuousOn_const.prodMk (continuousOn_id.prodMk ?_))
    exact (hgc b hb z hz).mono (prod_mono subset_rfl (subset_univ _))
  -- the fingerprint
  let F : (Λ × Finset ℂ × (ℂ → V n)) →
      Λ × ℝ × ℕ × Compacts ℂ × Compacts (ℂ × ℝ × (ℝ × ℝ) × (ℝ × V n)) ×
        (ℕ → Compacts (ℂ × (ℝ × V n))) := fun b =>
    (b.1, R b, b.2.1.card, n15mk (b.2.1 : Set ℂ), n15mk (Ge b), fun k => n15mk (Gi b k))
  let Nset : (Λ × Finset ℂ × (ℂ → V n)) → Set (Λ × Finset ℂ × (ℂ → V n)) := fun s => {b | ∃ η : ℝ, 0 < η ∧ η ≤ ε s ∧
      ‖b.1 - s.1‖ < η ∧
      (∃ σ : b.2.1 ≃ s.2.1, (∀ z : b.2.1, dist (z : ℂ) (σ z : ℂ) < η) ∧
        ∀ z : b.2.1, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
          dist (aCoord H (b.2.2 (cylEndAt z τ t)), proj H (b.2.2 (cylEndAt z τ t)))
            (aCoord H (s.2.2 (cylEndAt (σ z) τ t)), proj H (s.2.2 (cylEndAt (σ z) τ t))) < η) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ b.2.1 ∪ s.2.1, η ≤ dist z w) →
        dist (aCoord H (b.2.2 z), proj H (b.2.2 z)) (aCoord H (s.2.2 z), proj H (s.2.2 z)) < η}
  suffices hN : ∀ s ∈ B, ∃ U, IsOpen U ∧ F s ∈ U ∧ ∀ b ∈ B, F b ∈ U → b ∈ Nset s by
    obtain ⟨S, hSB, hSc, hcov⟩ := exists_countable_subset_forall_mem_of_secondCountable F B Nset hN
    exact ⟨S, hSB, hSc, fun b hb => hcov b hb⟩
  intro s hs
  -- constants for the base `s`
  set R₀ := R s with hR₀
  have hR₀pos : 0 < R₀ := hRpos s hs
  set η := min (ε s) (R₀ / 4) with hη
  have hηpos : 0 < η := lt_min (hε s hs) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hηpos
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_pos_dist_lt_of_dist_lt_of_isCompact (hDcpt s k) (hφuc s hs k) hηpos
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := n15_finset_uniform s.2.1
    (fun δ z => ∀ a ∈ Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1, ∀ a' ∈ Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1,
      ∀ y : ℝ × V n, dist a a' < δ → dist y (g s z a') < δ → dist y (g s z a) < η)
    (fun z δ δ' _ hle h a ha a' ha' y h1 h2 => h a ha a' ha' y (by linarith) (by linarith))
    (fun z hz => exists_pos_dist_lt_of_dist_lt_of_isCompact (isCompact_Icc.prod isCompact_Icc)
      ((hgc s hs z hz).mono (prod_mono subset_rfl (subset_univ _))) hηpos)
  set δ := min (min δ₁ δ₂) (min η (min (γ / 2) R₀)) with hδ
  have hδpos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hηpos (lt_min (by linarith) hR₀pos))
  have hδ₁le : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂le : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδγ : δ ≤ γ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδR : δ ≤ R₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨{x | x.1 ∈ ball s.1 η ∧ R₀ / 2 < x.2.1 ∧ x.2.2.1 = s.2.1.card ∧
      ((x.2.2.2.1 : Set ℂ) ⊆ thickening δ (s.2.1 : Set ℂ)) ∧
      (∀ z' ∈ s.2.1, ((x.2.2.2.1 : Set ℂ) ∩ ball z' δ).Nonempty) ∧
      ((x.2.2.2.2.1 : Set _) ⊆ thickening δ (Ge s)) ∧
      ((x.2.2.2.2.2 k : Set _) ⊆ thickening δ (Gi s k))}, ?_, ?_, ?_⟩
  · -- openness
    have hc1 : Continuous fun x : Λ × ℝ × ℕ × Compacts ℂ ×
        Compacts (ℂ × ℝ × (ℝ × ℝ) × (ℝ × V n)) × (ℕ → Compacts (ℂ × (ℝ × V n))) =>
        x.2.2.2.1 := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    refine (isOpen_ball.preimage continuous_fst).inter ?_
    refine (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter ?_
    refine ((isOpen_discrete {s.2.1.card}).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter ?_
    refine ((Compacts.isOpen_subsets_of_isOpen isOpen_thickening).preimage hc1).inter ?_
    refine IsOpen.inter ?_ ?_
    · have : {x : Λ × ℝ × ℕ × Compacts ℂ × Compacts (ℂ × ℝ × (ℝ × ℝ) × (ℝ × V n)) ×
          (ℕ → Compacts (ℂ × (ℝ × V n))) | ∀ z' ∈ s.2.1, ((x.2.2.2.1 : Set ℂ) ∩ ball z' δ).Nonempty} =
          ⋂ z' ∈ s.2.1, (fun x : Λ × ℝ × ℕ × Compacts ℂ ×
            Compacts (ℂ × ℝ × (ℝ × ℝ) × (ℝ × V n)) × (ℕ → Compacts (ℂ × (ℝ × V n))) =>
              x.2.2.2.1) ⁻¹' {K : Compacts ℂ | ((K : Set ℂ) ∩ ball z' δ).Nonempty} := by
        ext; simp
      have h := isOpen_biInter_finset (s := s.2.1) fun z' _ =>
        (Compacts.isOpen_inter_nonempty_of_isOpen (isOpen_ball (x := z') (ε := δ))).preimage hc1
      rw [← this] at h
      exact h
    refine IsOpen.inter ?_ ?_
    · exact (Compacts.isOpen_subsets_of_isOpen (isOpen_thickening (δ := δ) (E := Ge s))).preimage
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp continuous_snd))))
    · have hc : Continuous fun x : Λ × ℝ × ℕ × Compacts ℂ ×
          Compacts (ℂ × ℝ × (ℝ × ℝ) × (ℝ × V n)) × (ℕ → Compacts (ℂ × (ℝ × V n))) =>
          x.2.2.2.2.2 k := by fun_prop
      exact hc.isOpen_preimage _ (Compacts.isOpen_subsets_of_isOpen isOpen_thickening)
  · -- the base point belongs to its own neighbourhood
    refine ⟨mem_ball_self hηpos, by simp only [F]; linarith, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [F]; rw [n15mk_coe (s.2.1.finite_toSet.isCompact)]; exact self_subset_thickening hδpos _
    · intro z' hz'
      simp only [F]; rw [n15mk_coe (s.2.1.finite_toSet.isCompact)]
      exact ⟨z', hz', mem_ball_self hδpos⟩
    · simp only [F]; rw [n15mk_coe (hGecpt s hs)]; exact self_subset_thickening hδpos _
    · simp only [F]; rw [n15mk_coe (hGicpt s hs k)]; exact self_subset_thickening hδpos _
  · -- closeness
    intro b hb hU
    obtain ⟨hU1, hU2, hU3, hU4, hU5, hU6, hU7⟩ := hU
    simp only [F] at hU1 hU2 hU3 hU4 hU5 hU6 hU7
    rw [n15mk_coe (b.2.1.finite_toSet.isCompact)] at hU4 hU5
    rw [n15mk_coe (hGecpt b hb)] at hU6
    rw [n15mk_coe (hGicpt b hb k)] at hU7
    -- matching of punctures
    obtain ⟨σ, hσ⟩ := exists_equiv_dist_lt_of_card_eq b.2.1 s.2.1 δ hU3
      (fun x hx y hy hxy => by have := hRsep s hs x hx y hy hxy; linarith)
      (fun x hx => mem_thickening_iff.1 (hU4 hx))
      (fun y hy => by
        obtain ⟨x, hx1, hx2⟩ := hU5 y hy
        exact ⟨x, hx1, mem_ball.1 hx2⟩)
    refine ⟨η, hηpos, min_le_left _ _, ?_, ⟨σ, fun z => ((hσ z).1).trans_le hδη, ?_⟩, ?_⟩
    · rw [← dist_eq_norm]; exact mem_ball.1 hU1
    · -- the ends
      intro z τ t hρ
      set ρ := Real.exp (-(2 * π * τ)) with hρdef
      have hρpos : 0 < ρ := Real.exp_pos _
      have hρRb : ρ ∈ Ioc 0 (R b) := ⟨hρpos, by
        have := min_le_right (ε s) (R₀ / 4); linarith⟩
      have hρRs : ρ ∈ Ioc 0 R₀ := ⟨hρpos, by
        have := min_le_right (ε s) (R₀ / 4); linarith⟩
      have ht' : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have hcb : cylEndAt (z : ℂ) τ t = cwLoop z ρ (Int.fract t) := by
        rw [cylEndAt, n15_cwLoop_fract]
      have hcs : cylEndAt (σ z : ℂ) τ t = cwLoop (σ z) ρ (Int.fract t) := by
        rw [cylEndAt, n15_cwLoop_fract]
      have hPmem : ((z : ℂ), T b z, (ρ, Int.fract t), g b z (ρ, Int.fract t)) ∈ Ge b :=
        mem_iUnion₂.2 ⟨z, z.2, ⟨(ρ, Int.fract t), ⟨⟨hρpos.le, hρRb.2⟩, ht'⟩, rfl⟩⟩
      obtain ⟨q, hq, hqd⟩ := mem_thickening_iff.1 (hU6 hPmem)
      obtain ⟨z'', hz'', p'', hp'', rfl⟩ := mem_iUnion₂.1 hq
      have hd1 : dist (z : ℂ) z'' < δ := lt_of_le_of_lt (le_max_left _ _) hqd
      have hd2 : dist (T b z) (T s z'') < δ :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hqd
      have hd3 : dist ((ρ, Int.fract t) : ℝ × ℝ) p'' < δ :=
        lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hqd
      have hd4 : dist (g b z (ρ, Int.fract t)) (g s z'' p'') < δ :=
        lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hqd
      have hz''σ : z'' = σ z := (hσ z).2 z'' hz'' hd1
      subst hz''σ
      have hTeq : T b z = T s (σ z) := by
        by_contra hne
        obtain ⟨Q₁, hQ₁, hQ₁C⟩ := hTper b hb z z.2
        obtain ⟨Q₂, hQ₂, hQ₂C⟩ := hTper s hs (σ z) (σ z).2
        have := hgap Q₁ Q₂ hQ₁C hQ₂C (by rw [hQ₁, hQ₂]; exact hne)
        rw [hQ₁, hQ₂, ← Real.dist_eq] at this
        linarith
      have key := hδ₂' (σ z) (σ z).2 (ρ, Int.fract t) ⟨⟨hρpos.le, hρRs.2⟩, ht'⟩ p'' hp''
        (g b z (ρ, Int.fract t)) (hd3.trans_le hδ₂le) (hd4.trans_le hδ₂le)
      rw [hgeq b hb z z.2 ρ hρRb, hgeq s hs (σ z) (σ z).2 ρ hρRs, ← hTeq, n15_dist_shift] at key
      rw [hcb, hcs]
      exact key
    · -- the far region
      intro z hz hzw
      have hkη : 1 / ((k : ℝ) + 1) ≤ η := hk.le
      have hzb : z ∈ D b k := ⟨hz, fun w hw => hkη.trans (hzw w (Finset.mem_union_left _ hw))⟩
      have hzs : z ∈ D s k := ⟨hz, fun w hw => hkη.trans (hzw w (Finset.mem_union_right _ hw))⟩
      obtain ⟨q, hq, hqd⟩ := mem_thickening_iff.1 (hU7 (mem_image_of_mem _ hzb))
      obtain ⟨z'', hz'', rfl⟩ := hq
      have hd1 : dist z z'' < δ := lt_of_le_of_lt (le_max_left _ _) hqd
      have hd2 := lt_of_le_of_lt (le_max_right _ _) hqd
      exact hδ₁' z hzs z'' hz'' _ (hd1.trans_le hδ₁le) (hd2.trans_le hδ₁le)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    {Λ : Type} [NormedAddCommGroup Λ] [TopologicalSpace.SeparableSpace Λ]
    (B : Set (Λ × Finset ℂ × (ℂ → V n)))
    (hB : ∀ b ∈ B, (b.2.1 : Set ℂ) ⊆ ball 0 1 ∧ ContinuousOn b.2.2 (closedBall 0 1 \ b.2.1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ b.2.1, b.2.2 z ≠ 0) ∧
      ∀ z ∈ b.2.1, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H b.2.2 (cylEndAt z) Q (-1))
    (ε : Λ × Finset ℂ × (ℂ → V n) → ℝ) (hε : ∀ b ∈ B, 0 < ε b) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, ∃ η : ℝ, 0 < η ∧ η ≤ ε s ∧
      ‖b.1 - s.1‖ < η ∧
      (∃ σ : b.2.1 ≃ s.2.1, (∀ z : b.2.1, dist (z : ℂ) (σ z : ℂ) < η) ∧
        ∀ z : b.2.1, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
          dist (aCoord H (b.2.2 (cylEndAt z τ t)), proj H (b.2.2 (cylEndAt z τ t)))
            (aCoord H (s.2.2 (cylEndAt (σ z) τ t)), proj H (s.2.2 (cylEndAt (σ z) τ t))) < η) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ b.2.1 ∪ s.2.1, η ≤ dist z w) →
        dist (aCoord H (b.2.2 z), proj H (b.2.2 z)) (aCoord H (s.2.2 z), proj H (s.2.2 z)) < η :=
  exists_countable_close_cover_puncturedDisk_aux H hH C hQ B hB ε hε
