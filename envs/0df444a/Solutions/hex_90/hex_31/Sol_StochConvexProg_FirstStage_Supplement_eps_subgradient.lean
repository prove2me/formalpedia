-- Prove2me | solution 1 for StochConvexProg.FirstStage.Supplement.eps_subgradient
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:58.751429+00:00
-- url     : https://prove2.me/submissions/e729f178-73ce-4506-a5e8-9e94860064b6

import Mathlib
import Definitions.hex_55.hex_49.Def_StochConvexProg_Duality_Problem
import Definitions.hex_55.hex_eb.Def_StochConvexProg_Duality_Dual
import Definitions.hex_3a.hex_28.Def_StochConvexProg_FirstStage_Supplement_EpsSolutions

open MeasureTheory StochConvexProg.Duality

open StochConvexProg
open StochConvexProg.FirstStage
open StochConvexProg.FirstStage.Supplement

/-- Rockafellar–Wets (1976), p. 193, proof of Theorem 4: under the hypotheses of Theorem 4
(`C₁`, `C₂` bounded, `inf P < +∞`), for every `ε > 0` the `ε`-subgradient set `∂_εφ(0)` coincides
with `−M(ε)`: `y ∈ ∂_εφ(0)` if and only if `−y` is an `ε`-solution to `D`. -/
theorem solution {S : Type*} [MeasurableSpace S] {σ : Measure S}
    [IsProbabilityMeasure σ] {n₁ n₂ m₁ m₂ : ℕ} (pr : Problem S σ n₁ n₂ m₁ m₂)
    (hC₁ : Bornology.IsBounded pr.C₁) (hC₂ : Bornology.IsBounded pr.C₂) (hP : pr.infP < ⊤)
    (ε : ℝ) (hε : 0 < ε) (y : YSpace σ m₁ m₂) :
    y ∈ epsSubdiffZero pr.phi ε ↔ -y ∈ epsSolutions pr ε := by
      -- pairing with `-y`
      have hneg : ∀ u : USpace σ m₁ m₂, pairUY u (-y) = -pairUY u y := by
        intro u
        unfold pairUY
        have h1 : ∫ s, u.2 s ⬝ᵥ (-y).2 s ∂σ = ∫ s, -(u.2 s ⬝ᵥ y.2 s) ∂σ := by
          apply integral_congr_ae
          have := Lp.coeFn_neg y.2
          filter_upwards [this] with s hs
          simp only [Prod.snd_neg]
          rw [hs, Pi.neg_apply, dotProduct_neg]
        rw [h1, integral_neg]
        simp [Prod.fst_neg]
        ring
      have hzero : ∀ y' : YSpace σ m₁ m₂, pairUY (0 : USpace σ m₁ m₂) y' = 0 := by
        intro y'
        unfold pairUY
        have h1 : ∫ s, (0 : USpace σ m₁ m₂).2 s ⬝ᵥ y'.2 s ∂σ = ∫ s, (0:ℝ) ∂σ := by
          apply integral_congr_ae
          have := Lp.coeFn_zero (E := Fin m₂ → ℝ) (p := ⊤) (μ := σ)
          filter_upwards [this] with s hs
          simp only [Prod.snd_zero]
          rw [hs]
          simp
        rw [h1]
        simp
      -- weak duality
      have hweak : pr.supD ≤ pr.phi 0 := by
        unfold Problem.supD Problem.phi
        refine iSup_le fun y' => le_iInf fun x => ?_
        unfold Problem.dualObj Problem.Lag
        refine (iInf_le _ x).trans ((iInf_le _ (0 : USpace σ m₁ m₂)).trans ?_)
        rw [hzero]
        simp
      have hLinf : ∀ (n : ℕ) (v : Lp (Fin n → ℝ) ⊤ σ), ∀ᵐ s ∂σ, ‖v s‖ ≤ ‖v‖ := by
        intro n v
        have h := ae_le_eLpNormEssSup (μ := σ) (f := (v : S → Fin n → ℝ))
        have hfin : eLpNorm v ⊤ σ ≠ ⊤ := Lp.eLpNorm_ne_top v
        rw [eLpNorm_exponent_top] at hfin
        filter_upwards [h] with s hs
        rw [Lp.norm_def, eLpNorm_exponent_top, ← toReal_enorm]
        exact ENNReal.toReal_mono hfin hs
      have hmeas : ∀ (h : S → (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ), (∀ s, Continuous (h s)) →
          (∀ z, Measurable (fun s => h s z)) →
          ∀ g : S → (Fin n₁ → ℝ) × (Fin n₂ → ℝ), AEStronglyMeasurable g σ →
            AEStronglyMeasurable (fun s => h s (g s)) σ := by
        intro h hc hm g hg
        have hu : Measurable (Function.uncurry fun z s => h s z) :=
          measurable_uncurry_of_continuous_of_measurable (u := fun z s => h s z) (fun s => hc s) hm
        have h2 : Measurable fun s => Function.uncurry (fun z s => h s z) (hg.mk g s, s) :=
          hu.comp (hg.stronglyMeasurable_mk.measurable.prodMk measurable_id)
        refine h2.aestronglyMeasurable.congr ?_
        filter_upwards [hg.ae_eq_mk] with s hs
        simp [hs]
      have hcont : ∀ (h : S → (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ), (∀ s, ConvexOn ℝ Set.univ (h s)) →
          ∀ s, Continuous (h s) := by
        intro h hc s
        exact continuousOn_univ.1 ((hc s).continuousOn isOpen_univ)
      -- a convex function on the product, bounded on boxes by finitely many values
      have P3gen : ∀ (h : S → (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ),
          (∀ s, ConvexOn ℝ Set.univ (h s)) → (∀ z, Integrable (fun s => h s z) σ) →
          ∀ R : ℝ, 0 ≤ R → ∃ G : S → ℝ, Integrable G σ ∧
            ∀ s z, ‖z.1‖ ≤ R → ‖z.2‖ ≤ R → |h s z| ≤ G s := by
        intro h hconv hint R hR
        let V₁ : Set (Fin n₁ → ℝ) := Set.univ.pi (fun _ => ({-R, R} : Set ℝ))
        let V₂ : Set (Fin n₂ → ℝ) := Set.univ.pi (fun _ => ({-R, R} : Set ℝ))
        have hVf : (V₁ ×ˢ V₂).Finite :=
          (Set.Finite.pi fun _ => Set.toFinite _).prod (Set.Finite.pi fun _ => Set.toFinite _)
        have hcoord : ∀ t : ℝ, |t| ≤ R → t ∈ convexHull ℝ ({-R, R} : Set ℝ) := by
          intro t ht
          rw [convexHull_pair, segment_eq_Icc (by linarith)]
          exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
        have hbox : ∀ z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ), ‖z.1‖ ≤ R → ‖z.2‖ ≤ R →
            z ∈ convexHull ℝ (V₁ ×ˢ V₂) := by
          intro z h1 h2
          rw [convexHull_prod]
          refine ⟨mem_convexHull_pi fun i _ => hcoord _ ?_, mem_convexHull_pi fun i _ => hcoord _ ?_⟩
          · exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm z.1 i).trans h1)
          · exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm z.2 i).trans h2)
        refine ⟨fun s => 2 * |h s 0| + ∑ v ∈ hVf.toFinset, |h s v|, ?_, ?_⟩
        · refine ((hint 0).abs.const_mul 2).add ?_
          exact integrable_finsetSum _ fun v _ => (hint v).abs
        · intro s z h1 h2
          have hup : ∀ w : (Fin n₁ → ℝ) × (Fin n₂ → ℝ), ‖w.1‖ ≤ R → ‖w.2‖ ≤ R →
              h s w ≤ ∑ v ∈ hVf.toFinset, |h s v| := by
            intro w hw1 hw2
            obtain ⟨v, hv, hle⟩ := (hconv s).exists_ge_of_mem_convexHull (Set.subset_univ _)
              (hbox w hw1 hw2)
            refine hle.trans ((le_abs_self _).trans ?_)
            exact Finset.single_le_sum (f := fun v => |h s v|) (fun _ _ => abs_nonneg _)
              (hVf.mem_toFinset.2 hv)
          have h3 := hup z h1 h2
          have h4 := hup (-z) (by simpa using h1) (by simpa using h2)
          have h5 : h s 0 ≤ (1/2 : ℝ) * h s z + (1/2 : ℝ) * h s (-z) := by
            have := (hconv s).2 (Set.mem_univ z) (Set.mem_univ (-z)) (by norm_num : (0:ℝ) ≤ 1/2)
              (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
            simp only [smul_eq_mul, smul_neg] at this
            rw [← sub_eq_add_neg, sub_self] at this
            exact this
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (h s 0)]
          · linarith [abs_nonneg (h s 0)]
      have hι : ∀ n : ℕ, ∃ ι : Lp (Fin n → ℝ) ⊤ σ →ₗ[ℝ] (Fin n → Lp ℝ 2 σ),
          ∀ v i, (ι v i : S → ℝ) =ᵐ[σ] fun s => v s i := by
        intro n
        have hm : ∀ (v : Lp (Fin n → ℝ) ⊤ σ) i, MemLp (fun s => v s i) 2 σ := fun v i =>
          memLp_pi_iff.1 ((Lp.memLp v).mono_exponent le_top) i
        refine ⟨{ toFun := fun v i => (hm v i).toLp _, map_add' := ?_, map_smul' := ?_ }, ?_⟩
        · intro v w
          funext i
          apply Lp.ext
          filter_upwards [(hm (v + w) i).coeFn_toLp, (hm v i).coeFn_toLp, (hm w i).coeFn_toLp,
            Lp.coeFn_add ((hm v i).toLp _) ((hm w i).toLp _), Lp.coeFn_add v w] with s h1 h2 h3 h4 h5
          simp only [Pi.add_apply] at h4 ⊢
          rw [h1, h4, h2, h3, h5, Pi.add_apply, Pi.add_apply]
        · intro c v
          funext i
          apply Lp.ext
          filter_upwards [(hm (c • v) i).coeFn_toLp, (hm v i).coeFn_toLp,
            Lp.coeFn_smul c ((hm v i).toLp _), Lp.coeFn_smul c v] with s h1 h2 h4 h5
          simp only [Pi.smul_apply, RingHom.id_apply] at h4 ⊢
          rw [h1, h4, h2, h5, Pi.smul_apply, Pi.smul_apply]
        · intro v i
          exact (hm v i).coeFn_toLp
      have hInt : ∀ x : XSpace σ n₁ n₂, Integrable (fun s => pr.f₂₀ s x.1 (x.2 s)) σ := by
        intro x
        obtain ⟨G, hG, hGb⟩ := P3gen (fun s z => pr.f₂₀ s z.1 z.2) pr.f₂₀_convex
          (fun z => pr.f₂₀_integrable z.1 z.2) (max ‖x.1‖ ‖x.2‖) (le_max_of_le_left (norm_nonneg _))
        refine hG.mono' (hmeas (fun s z => pr.f₂₀ s z.1 z.2) (hcont _ pr.f₂₀_convex)
          (fun z => pr.f₂₀_measurable z.1 z.2) (fun s => (x.1, x.2 s))
          (aestronglyMeasurable_const.prodMk (Lp.aestronglyMeasurable x.2))) ?_
        filter_upwards [hLinf _ x.2] with s hs
        exact (Real.norm_eq_abs _).trans_le
          (hGb s (x.1, x.2 s) (le_max_left _ _) (hs.trans (le_max_right _ _)))
      have hFeas : ∀ x u (r : ℝ), pr.F x u ≤ r →
          pr.Feasible x u ∧ pr.f₁₀ x.1 + ∫ s, pr.f₂₀ s x.1 (x.2 s) ∂σ ≤ r := by
        intro x u r h
        unfold Problem.F at h
        split_ifs at h with hf
        · exact ⟨hf, by exact_mod_cast h⟩
        · simp at h
      have hFval : ∀ x u, pr.Feasible x u →
          pr.F x u = ((pr.f₁₀ x.1 + ∫ s, pr.f₂₀ s x.1 (x.2 s) ∂σ : ℝ) : EReal) := by
        intro x u h
        unfold Problem.F
        rw [if_pos h]
      have Fconv : ∀ x x' u u' (r r' a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
          pr.F x u ≤ r → pr.F x' u' ≤ r' → pr.F (a • x + b • x') (a • u + b • u') ≤ ↑(a * r + b * r') := by
        intro x x' u u' r r' a b ha hb hab h h'
        obtain ⟨⟨hC1, hf1, hae⟩, hc⟩ := hFeas x u r h
        obtain ⟨⟨hC1', hf1', hae'⟩, hc'⟩ := hFeas x' u' r' h'
        have hx2 : ((a • x + b • x').2 : S → Fin n₂ → ℝ) =ᵐ[σ] fun s => a • x.2 s + b • x'.2 s := by
          filter_upwards [Lp.coeFn_add (a • x.2) (b • x'.2), Lp.coeFn_smul a x.2,
            Lp.coeFn_smul b x'.2] with s h1 h2 h3
          simp only [Prod.snd_add, Prod.smul_snd]
          rw [h1, Pi.add_apply, h2, h3]; rfl
        have hu2 : ((a • u + b • u').2 : S → Fin m₂ → ℝ) =ᵐ[σ] fun s => a • u.2 s + b • u'.2 s := by
          filter_upwards [Lp.coeFn_add (a • u.2) (b • u'.2), Lp.coeFn_smul a u.2,
            Lp.coeFn_smul b u'.2] with s h1 h2 h3
          simp only [Prod.snd_add, Prod.smul_snd]
          rw [h1, Pi.add_apply, h2, h3]; rfl
        have hfeas : pr.Feasible (a • x + b • x') (a • u + b • u') := by
          refine ⟨?_, ?_, ?_⟩
          · exact pr.C₁_convex hC1 hC1' ha hb hab
          · intro i
            have := (pr.f₁_convex i).2 (Set.mem_univ x.1) (Set.mem_univ x'.1) ha hb hab
            simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            simp only [smul_eq_mul] at this
            nlinarith [hf1 i, hf1' i]
          · filter_upwards [hae, hae', hx2, hu2] with s h1 h2 h3 h4
            rw [h3, h4]
            refine ⟨pr.C₂_convex h1.1 h2.1 ha hb hab, fun i => ?_⟩
            have := (pr.f₂_convex i s).2 (Set.mem_univ (x.1, x.2 s)) (Set.mem_univ (x'.1, x'.2 s))
              ha hb hab
            simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
            simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith [h1.2 i, h2.2 i]
        rw [hFval _ _ hfeas, EReal.coe_le_coe_iff]
        have hcost1 := (pr.f₁₀_convex).2 (Set.mem_univ x.1) (Set.mem_univ x'.1) ha hb hab
        have hint : ∫ s, pr.f₂₀ s (a • x + b • x').1 ((a • x + b • x').2 s) ∂σ ≤
            a * ∫ s, pr.f₂₀ s x.1 (x.2 s) ∂σ + b * ∫ s, pr.f₂₀ s x'.1 (x'.2 s) ∂σ := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add
            ((hInt x).const_mul a) ((hInt x').const_mul b)]
          refine integral_mono_ae (hInt _) (((hInt x).const_mul a).add ((hInt x').const_mul b)) ?_
          filter_upwards [hx2] with s hs
          rw [hs]
          have := (pr.f₂₀_convex s).2 (Set.mem_univ (x.1, x.2 s)) (Set.mem_univ (x'.1, x'.2 s))
            ha hb hab
          simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this
        simp only [smul_eq_mul] at hcost1
        simp only [Prod.fst_add, Prod.smul_fst] at hint ⊢
        have e1 := mul_le_mul_of_nonneg_left hc ha
        have e2 := mul_le_mul_of_nonneg_left hc' hb
        linarith
      obtain ⟨ιU, hιU⟩ := hι m₂
      obtain ⟨ιX, hιX⟩ := hι n₂
      have hpiTIM : ∀ (n : ℕ) (F : ℕ → S → (Fin n → ℝ)) (G : S → Fin n → ℝ),
          (∀ i, TendstoInMeasure σ (fun k s => F k s i) Filter.atTop (fun s => G s i)) →
          TendstoInMeasure σ F Filter.atTop G := by
        intro n F G hF
        simp only [tendstoInMeasure_iff_dist] at hF ⊢
        intro ε hε
        have hsub : ∀ k, {s | ε ≤ dist (F k s) (G s)} ⊆ ⋃ i, {s | ε ≤ dist (F k s i) (G s i)} := by
          intro k s hs
          by_contra hn
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hn
          exact absurd hs (not_le.2 ((dist_pi_lt_iff hε).2 hn))
        have hsum : Filter.Tendsto (fun k => ∑ i, σ {s | ε ≤ dist (F k s i) (G s i)}) Filter.atTop
            (nhds 0) := by
          have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hF i ε hε
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun k => bot_le)
          fun k => (measure_mono (hsub k)).trans (measure_iUnion_fintype_le _ _)
      obtain ⟨R₁, hR₁⟩ := hC₁.subset_closedBall 0
      obtain ⟨R₂, hR₂⟩ := hC₂.subset_closedBall 0
      obtain ⟨R, hR0, hR1, hR2⟩ : ∃ R : ℝ, 0 ≤ R ∧ (∀ z ∈ pr.C₁, ‖z‖ ≤ R) ∧
          (∀ z ∈ pr.C₂, ‖z‖ ≤ R) := by
        refine ⟨max (max R₁ R₂) 0, le_max_right _ _, fun z hz => ?_, fun z hz => ?_⟩
        · have := hR₁ hz
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
        · have := hR₂ hz
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
      have P2 : ∀ β : ℝ, (∀ t : ℝ, 0 < t → ∃ x u, pr.F x u ≤ ↑(β + t) ∧ ‖u.1‖ ≤ t ∧
          ∀ i, ‖ιU u.2 i‖ ≤ t) → pr.phi 0 ≤ β := by
        intro β hcl
        let K : ℝ → Set (XSpace σ n₁ n₂) := fun t =>
          {x | ∃ u, pr.F x u ≤ ↑(β + t) ∧ ‖u.1‖ ≤ t ∧ ∀ i, ‖ιU u.2 i‖ ≤ t}
        have hKne : ∀ t, 0 < t → (K t).Nonempty := fun t ht =>
          let ⟨x, u, h⟩ := hcl t ht; ⟨x, u, h⟩
        have hKmono : ∀ t t', t ≤ t' → K t ⊆ K t' := by
          rintro t t' htt x ⟨u, h1, h2, h3⟩
          exact ⟨u, h1.trans (by exact_mod_cast (by linarith : β + t ≤ β + t')), h2.trans htt,
            fun i => (h3 i).trans htt⟩
        have hKmid : ∀ t x x', x ∈ K t → x' ∈ K t → ((1/2:ℝ) • x + (1/2:ℝ) • x') ∈ K t := by
          rintro t x x' ⟨u, h1, h2, h3⟩ ⟨u', h1', h2', h3'⟩
          refine ⟨(1/2:ℝ) • u + (1/2:ℝ) • u', ?_, ?_, ?_⟩
          · have := Fconv x x' u u' (β+t) (β+t) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
              h1 h1'
            refine this.trans (le_of_eq ?_); congr 1; ring
          · calc ‖((1/2:ℝ) • u + (1/2:ℝ) • u').1‖ ≤ ‖(1/2:ℝ) • u.1‖ + ‖(1/2:ℝ) • u'.1‖ :=
                norm_add_le _ _
              _ = (1/2) * ‖u.1‖ + (1/2) * ‖u'.1‖ := by rw [norm_smul, norm_smul]; norm_num
              _ ≤ t := by linarith
          · intro i
            have e : ιU ((1/2:ℝ) • u + (1/2:ℝ) • u').2 i =
                (1/2:ℝ) • ιU u.2 i + (1/2:ℝ) • ιU u'.2 i := by
              simp only [Prod.snd_add, Prod.smul_snd, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
            rw [e]
            calc _ ≤ ‖(1/2:ℝ) • ιU u.2 i‖ + ‖(1/2:ℝ) • ιU u'.2 i‖ := norm_add_le _ _
              _ = (1/2) * ‖ιU u.2 i‖ + (1/2) * ‖ιU u'.2 i‖ := by rw [norm_smul, norm_smul]; norm_num
              _ ≤ t := by linarith [h3 i, h3' i]
        let q : XSpace σ n₁ n₂ → ℝ := fun x => (∑ j, x.1 j ^ 2) + ∑ i, ‖ιX x.2 i‖ ^ 2
        have hq0 : ∀ x, 0 ≤ q x := fun x => add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hqbd : ∀ t x, x ∈ K t → q x ≤ n₁ * R ^ 2 + n₂ * R ^ 2 := by
          rintro t x ⟨u, h1, -, -⟩
          obtain ⟨⟨hC1, -, hae⟩, -⟩ := hFeas x u _ h1
          have hx1 : ‖x.1‖ ≤ R := hR1 _ hC1
          have e1 : ∑ j, x.1 j ^ 2 ≤ n₁ * R ^ 2 := by
            have : ∀ j, x.1 j ^ 2 ≤ R ^ 2 := fun j => by
              have := (norm_le_pi_norm x.1 j).trans hx1
              rw [Real.norm_eq_abs] at this
              exact sq_le_sq' (by linarith [neg_abs_le (x.1 j)]) (le_trans (le_abs_self _) this)
            calc _ ≤ ∑ j : Fin n₁, R ^ 2 := Finset.sum_le_sum fun j _ => this j
              _ = n₁ * R ^ 2 := by simp
          have e2 : ∀ i, ‖ιX x.2 i‖ ≤ R := fun i => by
            have := Lp.norm_le_of_ae_bound (f := ιX x.2 i) hR0 (by
              filter_upwards [hιX x.2 i, hae] with s h1 h2
              rw [h1]
              exact (norm_le_pi_norm (x.2 s) i).trans (hR2 _ h2.1))
            simpa [measureUnivNNReal] using this
          have e3 : ∑ i, ‖ιX x.2 i‖ ^ 2 ≤ n₂ * R ^ 2 := by
            calc _ ≤ ∑ i : Fin n₂, R ^ 2 :=
                  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (e2 i) 2
              _ = n₂ * R ^ 2 := by simp
          exact add_le_add e1 e3
        let d : ℕ → ℝ := fun k => sInf (q '' K (1 / ((k:ℝ) + 1)))
        have hbdd : ∀ t, BddBelow (q '' K t) := fun t => ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hq0 y⟩
        have hpos : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
        have hdle : ∀ (k : ℕ) x, x ∈ K (1 / ((k:ℝ) + 1)) → d k ≤ q x := fun k x hx =>
          csInf_le (hbdd _) ⟨x, hx, rfl⟩
        have hdmono : Monotone d := by
          intro k k' hkk
          refine csInf_le_csInf (hbdd _) ((hKne _ (hpos k')).image q) (Set.image_mono (hKmono _ _ ?_))
          gcongr
        have hdbd : ∀ k, d k ≤ n₁ * R ^ 2 + n₂ * R ^ 2 := by
          intro k
          obtain ⟨x, hx⟩ := hKne _ (hpos k)
          exact (hdle k x hx).trans (hqbd _ x hx)
        have hD := tendsto_atTop_ciSup hdmono ⟨_, by rintro _ ⟨k, rfl⟩; exact hdbd k⟩
        set D := ⨆ k, d k with hDdef
        have hdD : ∀ k, d k ≤ D := fun k => hdmono.ge_of_tendsto hD k
        have hsel : ∀ k : ℕ, ∃ x ∈ K (1 / ((k:ℝ) + 1)), q x < d k + 1 / ((k:ℝ) + 1) := by
          intro k
          obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt ((hKne _ (hpos k)).image q)
            (lt_add_of_pos_right (d k) (hpos k))
          exact ⟨x, hx, h⟩
        choose xs hxsK hxsq using hsel
        choose us hus1 hus2 hus3 using hxsK
        have hcb : ∀ k j, k ≤ j →
            (∑ l, ((xs j).1 l - (xs k).1 l) ^ 2) + ∑ i, ‖ιX (xs j).2 i - ιX (xs k).2 i‖ ^ 2 ≤
              2 * (D - d k) + 4 * (1 / ((k:ℝ) + 1)) := by
          intro k j hkj
          have hjk : 1 / ((j:ℝ) + 1) ≤ 1 / ((k:ℝ) + 1) := by gcongr
          have hj : xs j ∈ K (1 / ((k:ℝ) + 1)) :=
            hKmono _ _ hjk ⟨us j, hus1 j, hus2 j, hus3 j⟩
          have hk : xs k ∈ K (1 / ((k:ℝ) + 1)) := ⟨us k, hus1 k, hus2 k, hus3 k⟩
          have hm := hdle k _ (hKmid _ _ _ hj hk)
          have hqj := hxsq j
          have hqk := hxsq k
          have hdj := hdD j
          have e : ∀ i, ιX ((1/2:ℝ) • xs j + (1/2:ℝ) • xs k).2 i =
              (1/2:ℝ) • (ιX (xs j).2 i + ιX (xs k).2 i) := by
            intro i
            simp only [Prod.snd_add, Prod.smul_snd, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
              smul_add]
          have key1 : ∀ l, ((xs j).1 l - (xs k).1 l) ^ 2 = 2 * (xs j).1 l ^ 2 + 2 * (xs k).1 l ^ 2
              - 4 * ((1/2:ℝ) • xs j + (1/2:ℝ) • xs k).1 l ^ 2 := by
            intro l
            simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          have key2 : ∀ i, ‖ιX (xs j).2 i - ιX (xs k).2 i‖ ^ 2 = 2 * ‖ιX (xs j).2 i‖ ^ 2 +
              2 * ‖ιX (xs k).2 i‖ ^ 2 - 4 * ‖ιX ((1/2:ℝ) • xs j + (1/2:ℝ) • xs k).2 i‖ ^ 2 := by
            intro i
            rw [e i, norm_smul]
            have := parallelogram_law_with_norm ℝ (ιX (xs j).2 i) (ιX (xs k).2 i)
            norm_num
            nlinarith
          have iden : (∑ l, ((xs j).1 l - (xs k).1 l) ^ 2) +
              ∑ i, ‖ιX (xs j).2 i - ιX (xs k).2 i‖ ^ 2 =
              2 * q (xs j) + 2 * q (xs k) - 4 * q ((1/2:ℝ) • xs j + (1/2:ℝ) • xs k) := by
            rw [Finset.sum_congr rfl (fun l _ => key1 l), Finset.sum_congr rfl (fun i _ => key2 i)]
            simp only [q, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
          rw [iden]
          linarith
        let c : ℕ → ℝ := fun k => 2 * (D - d k) + 4 * (1 / ((k:ℝ) + 1))
        have hc0 : ∀ k, 0 ≤ c k := fun k => by
          have := hdD k; have := hpos k; simp only [c]; nlinarith
        let Φ : ℕ → (Fin n₁ → ℝ) × (Fin n₂ → Lp ℝ 2 σ) := fun k => ((xs k).1, ιX (xs k).2)
        have hdist : ∀ k j, k ≤ j → dist (Φ j) (Φ k) ≤ Real.sqrt (c k) := by
          intro k j hkj
          have h := hcb k j hkj
          rw [Prod.dist_eq]
          refine max_le ?_ ?_
          · refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun l => ?_
            rw [Real.dist_eq]
            apply Real.abs_le_sqrt
            refine le_trans ?_ h
            calc ((xs j).1 l - (xs k).1 l) ^ 2 ≤ ∑ l, ((xs j).1 l - (xs k).1 l) ^ 2 :=
                  Finset.single_le_sum (f := fun l => ((xs j).1 l - (xs k).1 l) ^ 2)
                    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
              _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun i => ?_
            rw [dist_eq_norm]
            have h2 : ‖ιX (xs j).2 i - ιX (xs k).2 i‖ ^ 2 ≤ c k := by
              refine le_trans ?_ h
              calc ‖ιX (xs j).2 i - ιX (xs k).2 i‖ ^ 2 ≤ ∑ i, ‖ιX (xs j).2 i - ιX (xs k).2 i‖ ^ 2 :=
                    Finset.single_le_sum (f := fun i => ‖ιX (xs j).2 i - ιX (xs k).2 i‖ ^ 2)
                      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
                _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have := Real.abs_le_sqrt h2
            rwa [abs_of_nonneg (norm_nonneg _)] at this
        have hc_lim : Filter.Tendsto c Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun k => D - d k) Filter.atTop (nhds (D - D)) :=
            tendsto_const_nhds.sub hD
          have h2 := (h1.const_mul 2).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4)
          simp only [sub_self, mul_zero, add_zero] at h2
          exact h2
        have hcauchy : CauchySeq Φ := by
          refine cauchySeq_of_le_tendsto_0 (fun N => 2 * Real.sqrt (c N)) (fun n m N hn hm => ?_) ?_
          · calc dist (Φ n) (Φ m) ≤ dist (Φ n) (Φ N) + dist (Φ m) (Φ N) := dist_triangle_right _ _ _
              _ ≤ Real.sqrt (c N) + Real.sqrt (c N) := add_le_add (hdist N n hn) (hdist N m hm)
              _ = 2 * Real.sqrt (c N) := by ring
          · have := (Real.continuous_sqrt.tendsto 0).comp hc_lim
            simpa using this.const_mul 2
        obtain ⟨⟨x1s, X⟩, hΦ⟩ := cauchySeq_tendsto_of_complete hcauchy
        have hx1lim : Filter.Tendsto (fun k => (xs k).1) Filter.atTop (nhds x1s) :=
          (continuous_fst.tendsto _).comp hΦ
        have hXlim : ∀ i, Filter.Tendsto (fun k => ιX (xs k).2 i) Filter.atTop (nhds (X i)) :=
          fun i => ((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto _).comp hΦ)
        have hfk : ∀ k, pr.Feasible (xs k) (us k) ∧
            pr.f₁₀ (xs k).1 + ∫ s, pr.f₂₀ s (xs k).1 ((xs k).2 s) ∂σ ≤ β + 1 / ((k:ℝ) + 1) :=
          fun k => hFeas _ _ _ (hus1 k)
        have hTx : TendstoInMeasure σ (fun k s => (xs k).2 s) Filter.atTop (fun s i => X i s) := by
          apply hpiTIM
          intro i
          exact (tendstoInMeasure_of_tendsto_Lp (hXlim i)).congr_left (fun k => hιX (xs k).2 i)
        have hTu : TendstoInMeasure σ (fun k s => (us k).2 s) Filter.atTop (fun s i => (0:ℝ)) := by
          apply hpiTIM
          intro i
          have hlim : Filter.Tendsto (fun k => ιU (us k).2 i) Filter.atTop (nhds 0) :=
            squeeze_zero_norm (fun k => hus3 k i) tendsto_one_div_add_atTop_nhds_zero_nat
          exact ((tendstoInMeasure_of_tendsto_Lp hlim).congr_left (fun k => hιU (us k).2 i)).congr_right
            (Lp.coeFn_zero ..)
        obtain ⟨ns, hns, hae1⟩ := hTx.exists_seq_tendsto_ae
        obtain ⟨ns', hns', hae2⟩ := (hTu.comp hns.tendsto_atTop).exists_seq_tendsto_ae
        let φ : ℕ → ℕ := fun k => ns (ns' k)
        have hφ : Filter.Tendsto φ Filter.atTop Filter.atTop :=
          hns.tendsto_atTop.comp hns'.tendsto_atTop
        have hae1' : ∀ᵐ s ∂σ, Filter.Tendsto (fun k => (xs (φ k)).2 s) Filter.atTop
            (nhds (fun i => X i s)) := by
          filter_upwards [hae1] with s hs
          exact hs.comp hns'.tendsto_atTop
        have hallk : ∀ᵐ s ∂σ, ∀ k, (xs k).2 s ∈ pr.C₂ ∧
            ∀ i, pr.f₂ i s (xs k).1 ((xs k).2 s) ≤ (us k).2 s i :=
          ae_all_iff.2 fun k => (hfk k).1.2.2
        let g : S → Fin n₂ → ℝ := fun s i => X i s
        have hgC : ∀ᵐ s ∂σ, g s ∈ pr.C₂ := by
          filter_upwards [hae1', hallk] with s h1 h2
          exact pr.C₂_closed.mem_of_tendsto h1 (Filter.Eventually.of_forall fun k => (h2 (φ k)).1)
        have hgm : AEStronglyMeasurable g σ :=
          aestronglyMeasurable_of_tendsto_ae _ (fun k => Lp.aestronglyMeasurable (xs (φ k)).2) hae1'
        have hgL : MemLp g ⊤ σ :=
          memLp_top_of_bound hgm R (by filter_upwards [hgC] with s hs; exact hR2 _ hs)
        let xstar : XSpace σ n₁ n₂ := (x1s, hgL.toLp g)
        have hx1C : x1s ∈ pr.C₁ := pr.C₁_closed.mem_of_tendsto hx1lim
          (Filter.Eventually.of_forall fun k => (hfk k).1.1)
        have hxlim1' : Filter.Tendsto (fun k => (xs (φ k)).1) Filter.atTop (nhds x1s) :=
          hx1lim.comp hφ
        have hf₂c : ∀ i s, Continuous (fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => pr.f₂ i s z.1 z.2) :=
          fun i => hcont (fun s z => pr.f₂ i s z.1 z.2) (pr.f₂_convex i)
        have hf₂₀c := hcont (fun s z => pr.f₂₀ s z.1 z.2) pr.f₂₀_convex
        have hf₁c : ∀ i, Continuous (pr.f₁ i) := fun i =>
          continuousOn_univ.1 ((pr.f₁_convex i).continuousOn isOpen_univ)
        have hf₁₀c : Continuous pr.f₁₀ := continuousOn_univ.1 (pr.f₁₀_convex.continuousOn isOpen_univ)
        have hfeas : pr.Feasible xstar 0 := by
          refine ⟨hx1C, fun i => ?_, ?_⟩
          · show pr.f₁ i x1s ≤ 0
            have h1 : Filter.Tendsto (fun k => pr.f₁ i (xs k).1) Filter.atTop (nhds (pr.f₁ i x1s)) :=
              ((hf₁c i).tendsto _).comp hx1lim
            refine le_of_tendsto_of_tendsto' h1 tendsto_one_div_add_atTop_nhds_zero_nat fun k => ?_
            calc pr.f₁ i (xs k).1 ≤ (us k).1 i := (hfk k).1.2.1 i
              _ ≤ ‖(us k).1‖ := (le_abs_self _).trans
                  ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i))
              _ ≤ _ := hus2 k
          · filter_upwards [hae1', hae2, hallk, hgL.coeFn_toLp,
              Lp.coeFn_zero (E := Fin m₂ → ℝ) (p := ⊤) (μ := σ)] with s h1 h2 h3 h4 h5
            show (hgL.toLp g) s ∈ pr.C₂ ∧
              ∀ i, pr.f₂ i s x1s ((hgL.toLp g) s) ≤ (0 : Lp (Fin m₂ → ℝ) ⊤ σ) s i
            rw [h4, h5]
            refine ⟨pr.C₂_closed.mem_of_tendsto h1 (Filter.Eventually.of_forall fun k => (h3 (φ k)).1),
              fun i => ?_⟩
            have hA : Filter.Tendsto (fun k => pr.f₂ i s (xs (φ k)).1 ((xs (φ k)).2 s)) Filter.atTop
                (nhds (pr.f₂ i s x1s (g s))) :=
              ((hf₂c i s).tendsto (x1s, g s)).comp (hxlim1'.prodMk_nhds h1)
            have hB : Filter.Tendsto (fun k => (us (φ k)).2 s i) Filter.atTop (nhds 0) :=
              ((continuous_apply i).tendsto _).comp h2
            exact le_of_tendsto_of_tendsto' hA hB fun k => (h3 (φ k)).2 i
        have hcost : pr.f₁₀ x1s + ∫ s, pr.f₂₀ s x1s ((hgL.toLp g) s) ∂σ ≤ β := by
          obtain ⟨G, hG, hGb⟩ := P3gen (fun s z => pr.f₂₀ s z.1 z.2) pr.f₂₀_convex
            (fun z => pr.f₂₀_integrable z.1 z.2) R hR0
          have hlimI : Filter.Tendsto (fun k => ∫ s, pr.f₂₀ s (xs (φ k)).1 ((xs (φ k)).2 s) ∂σ)
              Filter.atTop (nhds (∫ s, pr.f₂₀ s x1s ((hgL.toLp g) s) ∂σ)) := by
            refine tendsto_integral_of_dominated_convergence G
              (fun k => (hInt (xs (φ k))).aestronglyMeasurable) hG (fun k => ?_) ?_
            · filter_upwards [hallk] with s hs
              exact (Real.norm_eq_abs _).trans_le
                (hGb s ((xs (φ k)).1, (xs (φ k)).2 s) (hR1 _ (hfk (φ k)).1.1) (hR2 _ (hs (φ k)).1))
            · filter_upwards [hae1', hgL.coeFn_toLp] with s h1 h2
              rw [h2]
              exact ((hf₂₀c s).tendsto (x1s, g s)).comp (hxlim1'.prodMk_nhds h1)
          have hlim0 : Filter.Tendsto (fun k => pr.f₁₀ (xs (φ k)).1) Filter.atTop (nhds (pr.f₁₀ x1s)) :=
            (hf₁₀c.tendsto _).comp hxlim1'
          have hlimβ : Filter.Tendsto (fun k => β + 1 / ((φ k : ℝ) + 1)) Filter.atTop
              (nhds (β + 0)) :=
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ)
          rw [add_zero] at hlimβ
          exact le_of_tendsto_of_tendsto' (hlim0.add hlimI) hlimβ fun k => (hfk (φ k)).2
        calc pr.phi 0 ≤ pr.F xstar 0 := iInf_le _ _
          _ = _ := hFval _ _ hfeas
          _ ≤ β := by exact_mod_cast hcost
      have hFr : ∀ x u, pr.F x u = ⊤ ∨ ∃ r : ℝ, pr.F x u = r := by
        intro x u
        unfold Problem.F
        split_ifs
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inl rfl
      have P1 : ∀ (β : ℝ) (ι₂ : Lp (Fin m₂ → ℝ) ⊤ σ → (Fin m₂ → Lp ℝ 2 σ))
          (hι₂ : ∀ u₂ i, (ι₂ u₂ i : S → ℝ) =ᵐ[σ] fun s => u₂ s i)
          (A : Set ((Fin m₁ → ℝ) × (Fin m₂ → Lp ℝ 2 σ) × ℝ))
          (hA : A = {w | ∃ x u, ∃ r : ℝ, pr.F x u ≤ r ∧ w = (u.1, ι₂ u.2, r)})
          (hAc : Convex ℝ A) (hP : pr.infP < ⊤)
          (hnot : ((0 : Fin m₁ → ℝ), (0 : Fin m₂ → Lp ℝ 2 σ), β) ∉ closure A),
          (β : EReal) ≤ pr.supD := by
        intro β ι₂ hι₂ A hA hAc hP hnot
        obtain ⟨f, c₀, hfx, hfA⟩ := geometric_hahn_banach_point_closed hAc.closure isClosed_closure hnot
        have hfA' : ∀ a ∈ A, c₀ < f a := fun a ha => hfA a (subset_closure ha)
        -- decomposition of f
        have hdec : ∀ (a : Fin m₁ → ℝ) (b : Fin m₂ → Lp ℝ 2 σ) (r : ℝ),
            f (a, b, r) = (∑ j, a j * f (Pi.single j 1, 0, 0)) +
              (∑ i, f (0, Pi.single i (b i), 0)) + r * f (0, 0, 1) := by
          intro a b r
          have e : ((a, b, r) : (Fin m₁ → ℝ) × (Fin m₂ → Lp ℝ 2 σ) × ℝ) =
              (∑ j, a j • ((Pi.single j 1 : Fin m₁ → ℝ), (0 : Fin m₂ → Lp ℝ 2 σ), (0:ℝ))) +
              (∑ i, ((0 : Fin m₁ → ℝ), (Pi.single i (b i) : Fin m₂ → Lp ℝ 2 σ), (0:ℝ))) +
              r • ((0 : Fin m₁ → ℝ), (0 : Fin m₂ → Lp ℝ 2 σ), (1:ℝ)) := by
            ext
            · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
            · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
            · simp [Prod.snd_sum]
          rw [e, map_add, map_add, map_sum, map_sum, map_smul, smul_eq_mul]
          congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul]
        set c := f (0, 0, 1) with hc
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, pr.F x₀ 0 < ⊤ := by
          unfold Problem.infP at hP; exact iInf_lt_iff.1 hP
        obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, pr.F x₀ 0 = r := by
          rcases hFr x₀ 0 with h | h
          · exact absurd h hx₀.ne
          · exact h
        have hmem : ∀ x u (r : ℝ), pr.F x u ≤ r → (u.1, ι₂ u.2, r) ∈ A := by
          intro x u r h; rw [hA]; exact ⟨x, u, r, h, rfl⟩
        have hι0 : ι₂ (0 : USpace σ m₁ m₂).2 = 0 := by
          funext i
          apply Lp.ext
          filter_upwards [hι₂ 0 i, Lp.coeFn_zero (E := Fin m₂ → ℝ) (p := ⊤) (μ := σ),
            Lp.coeFn_zero (E := ℝ) (p := 2) (μ := σ)] with s h1 h2 h3
          rw [Prod.snd_zero, h1, h2]; simp only [Pi.zero_apply]; rw [h3]; rfl
        have hf0 : ∀ r : ℝ, f ((0 : USpace σ m₁ m₂).1, ι₂ (0 : USpace σ m₁ m₂).2, r) = r * c := by
          intro r
          have hz : f (0, 0, 0) = 0 := by rw [Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero]
          rw [hι0, hdec]
          simp [hz]
        have hcpos : 0 < c := by
          by_contra hcn
          push Not at hcn
          have h1 := hfA' _ (hmem x₀ 0 (max r₀ (c₀ / c)) (by rw [hr₀]; exact_mod_cast le_max_left _ _))
          rw [hf0] at h1
          have h2 : f (0, 0, β) = β * c := by
            have := hf0 β; rw [hι0] at this; simpa using this
          rw [h2] at hfx
          rcases hcn.lt_or_eq with hlt | heq
          · have h3 : c₀ / c ≤ max r₀ (c₀ / c) := le_max_right _ _
            have h4 : max r₀ (c₀ / c) * c ≤ c₀ / c * c := mul_le_mul_of_nonpos_right h3 hlt.le
            rw [div_mul_cancel₀ _ hlt.ne] at h4
            linarith
          · rw [heq] at h1 hfx; simp at h1 hfx; linarith
        -- Riesz
        let E : Fin m₂ → (Lp ℝ 2 σ →L[ℝ] ((Fin m₁ → ℝ) × (Fin m₂ → Lp ℝ 2 σ) × ℝ)) := fun i =>
          (ContinuousLinearMap.inr ℝ (Fin m₁ → ℝ) _).comp
            ((ContinuousLinearMap.inl ℝ _ ℝ).comp
              (ContinuousLinearMap.single ℝ (fun _ : Fin m₂ => Lp ℝ 2 σ) i))
        let g : Fin m₂ → Lp ℝ 2 σ := fun i =>
          (InnerProductSpace.toDual ℝ (Lp ℝ 2 σ)).symm (f.comp (E i))
        have hg : ∀ i (w : Lp ℝ 2 σ), f (0, Pi.single i w, 0) = ∫ s, w s * g i s ∂σ := by
          intro i w
          have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Lp ℝ 2 σ) (x := w)
            (y := f.comp (E i))
          rw [L2.inner_def] at h1
          simp only [ContinuousLinearMap.comp_apply] at h1
          have h2 : E i w = (0, Pi.single i w, 0) := rfl
          rw [h2] at h1
          rw [← h1]
          apply integral_congr_ae
          filter_upwards with s
          simp
          exact Or.inl rfl
        have hfβ : f (0, 0, β) = β * c := by
          have := hf0 β; rw [hι0] at this; simpa using this
        have hgm : ∀ i, MemLp (fun s => c⁻¹ * (g i : S → ℝ) s) 1 σ := fun i =>
          ((Lp.memLp (g i)).mono_exponent (by norm_num)).const_mul c⁻¹
        have hym : MemLp (fun s i => c⁻¹ * (g i : S → ℝ) s) 1 σ := memLp_pi_iff.2 hgm
        let y : YSpace σ m₁ m₂ := (fun j => c⁻¹ * f (Pi.single j 1, 0, 0), hym.toLp _)
        have hpair : ∀ u : USpace σ m₁ m₂, c * pairUY u y + 0 * c = f (u.1, ι₂ u.2, 0) := by
          intro u
          rw [hdec]
          unfold pairUY
          have hint : ∫ s, u.2 s ⬝ᵥ y.2 s ∂σ =
              ∑ i, c⁻¹ * ∫ s, (ι₂ u.2 i : S → ℝ) s * g i s ∂σ := by
            have hae : (fun s => u.2 s ⬝ᵥ y.2 s) =ᵐ[σ]
                fun s => ∑ i, c⁻¹ * ((ι₂ u.2 i : S → ℝ) s * g i s) := by
              have hall : ∀ᵐ s ∂σ, ∀ i, (ι₂ u.2 i : S → ℝ) s = u.2 s i :=
                ae_all_iff.2 fun i => hι₂ u.2 i
              filter_upwards [hall, hym.coeFn_toLp] with s h1 h2
              have h3 : y.2 s = fun i => c⁻¹ * (g i : S → ℝ) s := h2
              rw [h3]
              simp only [dotProduct]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [h1 i]; ring
            rw [integral_congr_ae hae, integral_finsetSum]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [integral_const_mul]
            · intro i _
              refine Integrable.const_mul ?_ _
              refine (L2.integrable_inner (𝕜 := ℝ) (ι₂ u.2 i) (g i)).congr (ae_of_all _ fun s => ?_)
              simp [mul_comm]
          rw [hint]
          simp only [hg, dotProduct]
          have hc0 : c ≠ 0 := hcpos.ne'
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 2
          · refine Finset.sum_congr rfl fun j _ => ?_
            show c * (u.1 j * (c⁻¹ * f (Pi.single j 1, 0, 0))) = _
            field_simp
          · refine Finset.sum_congr rfl fun i _ => ?_
            field_simp
        have hdual : (β : EReal) ≤ pr.dualObj y := by
          unfold Problem.dualObj Problem.Lag
          refine le_iInf fun x => le_iInf fun u => ?_
          rcases hFr x u with h | ⟨r, h⟩
          · rw [h]; simp
          · rw [h, ← EReal.coe_add, EReal.coe_le_coe_iff]
            have h1 := hfA' _ (hmem x u r h.le)
            have h0 := hpair u
            rw [hdec] at h0 h1
            have h4 : β * c < (pairUY u y + r) * c := by nlinarith
            exact (lt_of_mul_lt_mul_right h4 hcpos.le).le
        exact hdual.trans (le_iSup (fun y => pr.dualObj y) y)
      obtain ⟨A, hA⟩ : ∃ A : Set ((Fin m₁ → ℝ) × (Fin m₂ → Lp ℝ 2 σ) × ℝ),
          A = {w | ∃ x u, ∃ r : ℝ, pr.F x u ≤ r ∧ w = (u.1, ιU u.2, r)} := ⟨_, rfl⟩
      have hAc : Convex ℝ A := by
        intro w hw w' hw' a b ha hb hab
        rw [hA] at hw hw' ⊢
        obtain ⟨x, u, r, h, rfl⟩ := hw
        obtain ⟨x', u', r', h', rfl⟩ := hw'
        refine ⟨a • x + b • x', a • u + b • u', a * r + b * r', Fconv x x' u u' r r' a b ha hb hab h h', ?_⟩
        simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
          Prod.smul_snd, map_add, map_smul, smul_eq_mul]
      have hstrong' : ∀ β : ℝ, (β : EReal) < pr.phi 0 → (β : EReal) ≤ pr.supD := by
        intro β hβ
        refine P1 β ιU hιU A hA hAc hP ?_
        intro hcl
        have hle : pr.phi 0 ≤ β := by
          refine P2 β fun t ht => ?_
          obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.1 hcl t ht
          rw [hA] at hw
          obtain ⟨x, u, r, h, rfl⟩ := hw
          rw [Prod.dist_eq, Prod.dist_eq] at hdw
          have h1 : dist (0 : Fin m₁ → ℝ) u.1 < t := lt_of_le_of_lt (le_max_left _ _) hdw
          have h2 : dist (0 : Fin m₂ → Lp ℝ 2 σ) (ιU u.2) < t :=
            lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hdw
          have h3 : dist β r < t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hdw
          refine ⟨x, u, h.trans ?_, ?_, fun i => ?_⟩
          · rw [Real.dist_eq, abs_lt] at h3
            exact_mod_cast (by linarith : r ≤ β + t)
          · rw [dist_comm, dist_zero_right] at h1; exact h1.le
          · rw [dist_comm, dist_zero_right] at h2
            exact (norm_le_pi_norm (ιU u.2) i).trans h2.le
        exact absurd hβ (not_lt.2 hle)

      -- strong duality (Theorem 3)
      have hstrong : pr.phi 0 ≤ pr.supD := by
        by_contra hcon
        rw [not_le] at hcon
        obtain ⟨β, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
        exact absurd (hstrong' β h2) (not_le.2 h1)
      -- EReal algebra
      have alg : ∀ (A c : EReal) (b : ℝ), A + (b : EReal) ≤ c ↔ A ≤ ((-b : ℝ) : EReal) + c := by
        intro A c b
        induction A using EReal.rec <;> induction c using EReal.rec
        · simp
        · simp
        · simp
        · simp
        · rename_i a c
          rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
          constructor <;> intro h <;> linarith
        · simp
        · simp
        · rename_i c
          rw [← EReal.coe_add]
          simp only [top_le_iff, EReal.coe_ne_top, iff_false]
          intro h
          rw [EReal.top_add_coe, top_le_iff] at h
          exact EReal.coe_ne_top c h
        · simp
      have heq : pr.phi 0 = pr.supD := le_antisymm hstrong hweak
      simp only [epsSubdiffZero, epsSolutions, Set.mem_ofPred_eq]
      rw [← heq]
      unfold Problem.dualObj Problem.Lag
      constructor
      · intro h
        refine le_iInf fun x => le_iInf fun u => ?_
        rw [hneg, ← alg]
        exact (h u).trans (iInf_le (fun x => pr.F x u) x)
      · intro h u
        refine le_iInf fun x => ?_
        have h2 := h.trans ((iInf_le _ x).trans (iInf_le _ u))
        rw [hneg] at h2
        exact (alg _ _ _).2 h2
