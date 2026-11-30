-- Prove2me | solution 1 for NCPSeqOpt.AugLag.Supplement.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:42.60092+00:00
-- url     : https://prove2.me/submissions/1fd50c87-654e-493d-a1ff-7862a2806850

import Mathlib
import Definitions.hex_4f.hex_b4.Def_MoreauProx_Decomposition_Cones
import Definitions.hex_2b.hex_af.Def_NCPSeqOpt_AugLag_Setting
import Definitions.hex_24.hex_c2.Def_StrictCQ_CAKKT_Setting
import Definitions.hex_5f.hex_ee.Def_NCPSeqOpt_AugLag_Supplement_Setting

open NCPSeqOpt
open NCPSeqOpt.AugLag
open NCPSeqOpt.AugLag.Supplement

open MoreauProx.Decomposition NCPSeqOpt.AugLag
open scoped InnerProductSpace
open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → E) (hG : ContDiff ℝ 1 G)
    (K : Set E) (hK : IsClosedConvexCone K)
    (xbar : EuclideanSpace ℝ (Fin n)) (hfeas : G xbar ∈ K)
    (hreg : IsCAKKTRegular G K xbar) :
    IsClosed (KC G K xbar 0) ∧ KC G K xbar 0 = polarCone (linTangentCone G K xbar) := by
      -- Part 1: closedness
      have hclosed : IsClosed (KC G K xbar 0) := by
        apply isClosed_of_closure_subset
        intro w hw
        rw [mem_closure_iff_seq_limit] at hw
        obtain ⟨v, hv, hvt⟩ := hw
        apply hreg
        exact ⟨fun _ => (xbar, 0), v, fun _ => Set.mem_univ _, tendsto_const_nhds, hvt, hv⟩
      refine ⟨hclosed, ?_⟩
      set g := G xbar with hg
      set A := fderiv ℝ G xbar with hA
      obtain ⟨_, _, hKconv, hKcone⟩ := hK
      have hKadd : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K := by
        intro a ha b hb
        have h1 := hKconv ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
        have h2 := hKcone _ h1 2 (by norm_num)
        have : (2:ℝ) • ((1/2:ℝ) • a + (1/2:ℝ) • b) = a + b := by
          rw [smul_add, smul_smul, smul_smul]; norm_num
        rwa [this] at h2
      have h0K : (0:E) ∈ K := by simpa using hKcone g hfeas 0 le_rfl
      -- projections
      have hprojK : proj K g = g := by
        have hex : ∃ v, IsProj K g v := ⟨g, hfeas, fun u _ => by simp⟩
        unfold proj
        rw [dif_pos hex]
        obtain ⟨_, h2⟩ := hex.choose_spec
        have := h2 g hfeas
        simp at this
        exact (sub_eq_zero.mp this).symm
      have hprojP : proj (polarCone K) g = 0 := by
        have hz : IsProj (polarCone K) g 0 := by
          refine ⟨fun x _ => by simp, fun u hu => ?_⟩
          have hgu : ⟪g, u⟫_ℝ ≤ 0 := hu g hfeas
          rw [sub_zero]
          have : ‖g‖ ^ 2 ≤ ‖g - u‖ ^ 2 := by
            rw [norm_sub_sq_real]; nlinarith [sq_nonneg ‖u‖]
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp this
        have hex : ∃ v, IsProj (polarCone K) g v := ⟨0, hz⟩
        unfold proj
        rw [dif_pos hex]
        obtain ⟨h1, h2⟩ := hex.choose_spec
        have := h2 0 hz.1
        set v := hex.choose
        have hgv : ⟪g, v⟫_ℝ ≤ 0 := h1 g hfeas
        rw [sub_zero] at this
        have h3 : ‖g - v‖ ^ 2 ≤ ‖g‖ ^ 2 := by gcongr
        rw [norm_sub_sq_real] at h3
        have : ‖v‖ ^ 2 ≤ 0 := by nlinarith
        have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
        exact norm_eq_zero.mp this
      -- characterization of KC 0
      have hKC : ∀ w, w ∈ KC G K xbar 0 ↔ ∃ Λ ∈ polarCone K, ⟪Λ, g⟫_ℝ = 0 ∧ adjD G xbar Λ = w := by
        intro w
        unfold KC
        simp only [Set.mem_ofPred_eq, ← hg, hprojK, hprojP, inner_zero_right, abs_zero]
        constructor
        · rintro ⟨Λ, hΛ, hm, hw⟩
          refine ⟨Λ, hΛ, ?_, hw⟩
          have := (max_le_iff.mp hm).1
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        · rintro ⟨Λ, hΛ, hm, hw⟩
          exact ⟨Λ, hΛ, by simp [hm], hw⟩
      -- tangent cone lemma
      have hT : ∀ v : E, (∀ Λ ∈ polarCone K, ⟪Λ, g⟫_ℝ = 0 → ⟪v, Λ⟫_ℝ ≤ 0) →
          v ∈ tangentConeE K g := by
        intro v hv
        set D : Set E := {u | ∃ k ∈ K, ∃ s : ℝ, u = k + s • g} with hD
        have hDconv : Convex ℝ D := by
          rintro _ ⟨k1, hk1, s1, rfl⟩ _ ⟨k2, hk2, s2, rfl⟩ a b ha hb hab
          refine ⟨a • k1 + b • k2, hKconv hk1 hk2 ha hb hab, a * s1 + b * s2, ?_⟩
          simp only [smul_add, smul_smul, add_smul]; abel
        have hvD : v ∈ closure D := by
          by_contra hvn
          obtain ⟨f, u, hfu, hfv⟩ := geometric_hahn_banach_closed_point hDconv.closure isClosed_closure hvn
          have hmem : ∀ x ∈ D, f x < u := fun x hx => hfu x (subset_closure hx)
          have hu : 0 < u := by
            have := hmem 0 ⟨0, h0K, 0, by simp⟩
            simpa using this
          have hfK : ∀ k ∈ K, f k ≤ 0 := by
            intro k hk
            by_contra hpos
            push Not at hpos
            have := hmem ((u / f k) • k) ⟨_, hKcone k hk _ (div_nonneg hu.le hpos.le), 0, by simp⟩
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
            exact lt_irrefl _ this
          have hfg : f g = 0 := by
            by_contra hne
            have := hmem ((u / f g) • g) ⟨0, h0K, u / f g, by simp⟩
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
            exact lt_irrefl _ this
          set Λ := (InnerProductSpace.toDual ℝ E).symm f
          have hΛ : ∀ x, ⟪Λ, x⟫_ℝ = f x := fun x => InnerProductSpace.toDual_symm_apply
          have h1 : Λ ∈ polarCone K := by
            intro x hx
            rw [real_inner_comm, hΛ]; exact hfK x hx
          have h2 := hv Λ h1 (by rw [hΛ, hfg])
          rw [real_inner_comm, hΛ] at h2
          linarith
        rw [mem_closure_iff_seq_limit] at hvD
        obtain ⟨x, hxD, hxt⟩ := hvD
        choose k hk s hs using hxD
        refine ⟨fun m => 1 / (((m:ℝ) + 1) * (1 + |s m|)), x, fun m => by positivity, ?_, hxt, ?_⟩
        · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            tendsto_one_div_add_atTop_nhds_zero_nat
          · intro m; positivity
          · intro m
            apply one_div_le_one_div_of_le (by positivity)
            have : 0 ≤ (m:ℝ) * |s m| + |s m| := by positivity
            nlinarith
        · intro m
          have ht : 0 < 1 / (((m:ℝ) + 1) * (1 + |s m|)) := by positivity
          set t := 1 / (((m:ℝ) + 1) * (1 + |s m|)) with htdef
          have hts : -1 ≤ t * s m := by
            have h1 : t * (((m:ℝ) + 1) * (1 + |s m|)) = 1 := by
              rw [htdef]; field_simp
            have h2 : t * |s m| ≤ 1 := by
              have : 0 ≤ (m:ℝ) * (1 + |s m|) + 1 := by positivity
              nlinarith [abs_nonneg (s m)]
            have h3 : -(t * |s m|) ≤ t * s m := by
              rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) ht.le
            linarith
          rw [hs m]
          have : g + t • (k m + s m • g) = (1 + t * s m) • g + t • k m := by
            simp only [smul_add, smul_smul, add_smul, one_smul]; abel
          rw [this]
          exact hKadd _ (hKcone g hfeas _ (by linarith)) _ (hKcone _ (hk m) _ ht.le)
      apply Set.Subset.antisymm
      · intro w hw
        obtain ⟨Λ, hΛ, hΛg, rfl⟩ := (hKC w).mp hw
        intro d hd
        have hdT : A d ∈ tangentConeE K g := hd
        obtain ⟨t, dk, htpos, _, hdk, hmem⟩ := hdT
        rw [real_inner_comm]
        unfold adjD
        rw [ContinuousLinearMap.adjoint_inner_left]
        have hle : ∀ m, ⟪Λ, dk m⟫_ℝ ≤ 0 := by
          intro m
          have := hΛ _ (hmem m)
          rw [real_inner_comm, inner_add_right, hΛg, zero_add, inner_smul_right] at this
          exact nonpos_of_mul_nonpos_right this (htpos m)
        have hlim : Tendsto (fun m => ⟪Λ, dk m⟫_ℝ) atTop (𝓝 ⟪Λ, A d⟫_ℝ) :=
          (continuous_const.inner continuous_id).continuousAt.tendsto.comp hdk
        exact le_of_tendsto' hlim hle
      · intro w hw
        by_contra hwn
        have hconv : Convex ℝ (KC G K xbar 0) := by
          intro a ha b hb α β hα hβ _
          obtain ⟨Λ1, h1, h1g, rfl⟩ := (hKC a).mp ha
          obtain ⟨Λ2, h2, h2g, rfl⟩ := (hKC b).mp hb
          rw [hKC]
          refine ⟨α • Λ1 + β • Λ2, ?_, ?_, by simp⟩
          · intro x hx
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            have := h1 x hx; have := h2 x hx
            nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨hα, h1 x hx⟩), mul_nonpos_iff.mpr (Or.inl ⟨hβ, h2 x hx⟩)]
          · rw [inner_add_left, inner_smul_left, inner_smul_left, h1g, h2g]; simp
        obtain ⟨f, u, hfu, hfw⟩ := geometric_hahn_banach_closed_point hconv hclosed hwn
        have hu : 0 < u := by
          have := hfu 0 ((hKC 0).mpr ⟨0, fun x _ => by simp, by simp, by simp⟩)
          simpa using this
        have hfC : ∀ c ∈ KC G K xbar 0, f c ≤ 0 := by
          intro c hc
          by_contra hpos
          push Not at hpos
          obtain ⟨Λ, hΛ, hΛg, rfl⟩ := (hKC c).mp hc
          have hm : (u / f (adjD G xbar Λ)) • adjD G xbar Λ ∈ KC G K xbar 0 := by
            rw [hKC]
            refine ⟨(u / f (adjD G xbar Λ)) • Λ, ?_, ?_, by simp⟩
            · intro x hx
              rw [inner_smul_right]
              exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hu.le hpos.le) (hΛ x hx)
            · rw [inner_smul_left, hΛg]; simp
          have := hfu _ hm
          rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
          exact lt_irrefl _ this
        set d := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
        have hd : ∀ x, ⟪d, x⟫_ℝ = f x := fun x => InnerProductSpace.toDual_symm_apply
        have hdL : d ∈ linTangentCone G K xbar := by
          show A d ∈ tangentConeE K g
          apply hT
          intro Λ hΛ hΛg
          have := hfC _ ((hKC _).mpr ⟨Λ, hΛ, hΛg, rfl⟩)
          rw [← hd, real_inner_comm] at this
          unfold adjD at this
          rw [ContinuousLinearMap.adjoint_inner_left] at this
          rwa [real_inner_comm]
        have := hw d hdL
        rw [hd] at this
        linarith
