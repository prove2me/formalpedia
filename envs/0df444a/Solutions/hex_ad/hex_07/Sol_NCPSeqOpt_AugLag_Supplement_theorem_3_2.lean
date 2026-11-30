-- Prove2me | solution 1 for NCPSeqOpt.AugLag.Supplement.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:01.874529+00:00
-- url     : https://prove2.me/submissions/16f85a4d-c82c-4b90-8c9e-f5feaef00942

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
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 1 f)
    (G : EuclideanSpace ℝ (Fin n) → E) (hG : ContDiff ℝ 1 G)
    (K : Set E) (hK : IsClosedConvexCone K)
    (xbar : EuclideanSpace ℝ (Fin n)) (hmin : IsLocalMinNCP f G K xbar) :
    IsCAKKT f G K xbar := by
      classical
      have hchar (C : Set E) (hc : Convex ℝ C) (w z : E) :
          IsProj C w z ↔ z ∈ C ∧ ∀ u ∈ C, ⟪w-z, u-z⟫_ℝ ≤ 0 := by
        constructor
        · rintro ⟨hz, hm⟩
          let : Nonempty C := ⟨⟨z, hz⟩⟩
          refine ⟨hz, (norm_eq_iInf_iff_real_inner_le_zero hc hz).mp ?_⟩
          apply le_antisymm
          · exact le_ciInf (fun u => hm u u.property)
          · exact ciInf_le (f := fun u : C => ‖w - (u : E)‖)
              ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ ⟨z, hz⟩
        · rintro ⟨hz, hv⟩
          let : Nonempty C := ⟨⟨z, hz⟩⟩
          refine ⟨hz, ?_⟩
          have he := (norm_eq_iInf_iff_real_inner_le_zero hc hz).mpr hv
          intro u hu
          rw [he]
          exact ciInf_le (f := fun v : C => ‖w - (v : E)‖)
            ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ ⟨u, hu⟩
      have huniq (C : Set E) (hc : Convex ℝ C) (w a b : E)
          (ha : IsProj C w a) (hb : IsProj C w b) : a = b := by
        have ha' := ((hchar C hc w a).mp ha).2 b hb.1
        have hb' := ((hchar C hc w b).mp hb).2 a ha.1
        have hs := real_inner_self_eq_norm_sq (a-b)
        have hs' : ⟪a-b,a-b⟫_ℝ ≤ 0 := by
          simp only [inner_sub_left, inner_sub_right, real_inner_comm] at *
          linarith
        have : ‖a-b‖ = 0 := by nlinarith [norm_nonneg (a-b)]
        exact sub_eq_zero.mp (norm_eq_zero.mp this)
      have hspec (C : Set E) (hc : IsClosed C) (hne : C.Nonempty) (w : E) :
          IsProj C w (proj C w) := by
        have hex : ∃ z, IsProj C w z := by
          obtain ⟨z, hz, he⟩ := hc.exists_infDist_eq_dist hne w
          refine ⟨z, hz, ?_⟩
          intro u hu
          simpa only [dist_eq_norm] using he.symm.trans_le (Metric.infDist_le_dist_of_mem hu)
        unfold proj
        rw [dif_pos hex]
        exact hex.choose_spec
      have hzero : (0 : E) ∈ K := by
        obtain ⟨v, hv⟩ := hK.1
        simpa using hK.2.2.2 v hv 0 le_rfl
      have hpolarConv : Convex ℝ (polarCone K) := by
        intro a ha b hb s t hs ht hst u hu
        simp only [inner_add_right, inner_smul_right]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (ha u hu))
          (mul_nonpos_of_nonneg_of_nonpos ht (hb u hu))
      have hpolarClosed : IsClosed (polarCone K) := by
        change IsClosed {v : E | ∀ u ∈ K, ⟪u,v⟫_ℝ ≤ 0}
        simp only [Set.ofPred_forall]
        exact isClosed_iInter (fun u => isClosed_iInter (fun _ => isClosed_le (by fun_prop) continuous_const))
      have hpolarNe : (polarCone K).Nonempty := ⟨0, by intro u hu; simp⟩
      have hdecomp (w : E) :
          w - proj K w ∈ polarCone K ∧
          ⟪w-proj K w, proj K w⟫_ℝ = 0 ∧
          proj (polarCone K) w = w - proj K w ∧
          Metric.infDist w K = ‖w-proj K w‖ := by
        let z := proj K w
        have hz := hspec K hK.2.1 hK.1 w
        have hv := ((hchar K hK.2.2.1 w z).mp hz).2
        have h0 := hv 0 hzero
        have h2 := hv (2 • z) (hK.2.2.2 z hz.1 2 (by norm_num))
        have ho : ⟪w-z,z⟫_ℝ = 0 := by
          simp only [zero_sub, inner_neg_right] at h0
          have he : (2 : ℝ) • z - z = z := by module
          rw [he] at h2
          linarith
        have hp : w-z ∈ polarCone K := by
          intro u hu
          have := hv u hu
          rw [inner_sub_right, ho, sub_zero] at this
          rwa [real_inner_comm]
        have hpr : IsProj (polarCone K) w (w-z) := by
          apply (hchar _ hpolarConv _ _).mpr
          refine ⟨hp, ?_⟩
          intro u hu
          have he : w - (w-z) = z := by abel
          have ho' : ⟪z,w-z⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho
          rw [he, inner_sub_right, ho', sub_zero]
          exact hu z hz.1
        refine ⟨hp, ho, huniq _ hpolarConv w _ _ (hspec _ hpolarClosed hpolarNe w) hpr, ?_⟩
        apply le_antisymm
        · simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hz.1 (x := w)
        · let : Nonempty K := hK.1.to_subtype
          rw [Metric.infDist_eq_iInf]
          exact le_ciInf (fun u => by simpa only [dist_eq_norm] using hz.2 u u.property)
      rcases hmin with ⟨hfeas, δ, hδ, hloc⟩
      let B := Metric.closedBall xbar δ
      have hBc : IsCompact B := isCompact_closedBall _ _
      have hxb : xbar ∈ B := Metric.mem_closedBall_self hδ.le
      let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x =>
        f x + ‖x-xbar‖^2 + ((k : ℝ)+1) * Metric.infDist (G x) K ^ 2
      have hFcont (k : ℕ) : Continuous (F k) := by
        dsimp [F]
        exact (hf.continuous.add (by fun_prop)).add
          (continuous_const.mul (((Metric.continuous_infDist_pt (s := K)).comp hG.continuous).pow 2))
      have hchoose (k : ℕ) : ∃ x ∈ B, IsMinOn (F k) B x :=
        hBc.exists_isMinOn ⟨xbar, hxb⟩ (hFcont k).continuousOn
      choose x hx hxmin using hchoose
      have hbound (k : ℕ) :
          f (x k) + ‖x k-xbar‖^2 + ((k : ℝ)+1) * Metric.infDist (G (x k)) K ^ 2 ≤ f xbar := by
        have := hxmin k hxb
        simpa [F, Metric.infDist_zero_of_mem hfeas] using this
      obtain ⟨a, haB, r, hr, hxa⟩ := hBc.tendsto_subseq hx
      have hrreal : Tendsto (fun k => ((r k : ℕ) : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop)
      have hinv : Tendsto (fun k => (((r k : ℕ) : ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hrreal
      have hfa : Tendsto (fun k => f (x (r k))) atTop (𝓝 (f a)) := hf.continuous.continuousAt.tendsto.comp hxa
      have hda : Tendsto (fun k => ‖x (r k)-xbar‖^2) atTop (𝓝 (‖a-xbar‖^2)) :=
        ((hxa.sub tendsto_const_nhds).norm).pow 2
      have hdist0 : Tendsto (fun k => Metric.infDist (G (x (r k))) K ^ 2) atTop (𝓝 0) := by
        have hc : Tendsto (fun _ : ℕ => f xbar) atTop (𝓝 (f xbar)) := tendsto_const_nhds
        have hu := hinv.mul (hc.sub hfa)
        simp only [zero_mul] at hu
        apply squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) hu
        have hb := hbound (r k)
        have hp : 0 < (r k : ℝ)+1 := by positivity
        rw [mul_comm, ← div_eq_mul_inv]
        apply (le_div_iff₀ hp).mpr
        change Metric.infDist (G (x (r k))) K ^ 2 * ((r k : ℝ)+1) ≤ f xbar - f (x (r k))
        nlinarith [sq_nonneg ‖x (r k)-xbar‖]
      have hdistlim : Tendsto (fun k => Metric.infDist (G (x (r k))) K ^ 2)
          atTop (𝓝 (Metric.infDist (G a) K ^ 2)) :=
        (((Metric.continuous_infDist_pt (s := K)).comp hG.continuous).continuousAt.tendsto.comp hxa).pow 2
      have haf : G a ∈ K := by
        apply (hK.2.1.mem_iff_infDist_zero hK.1).mpr
        have := tendsto_nhds_unique hdistlim hdist0
        nlinarith [Metric.infDist_nonneg (x := G a) (s := K)]
      have hale : f a + ‖a-xbar‖^2 ≤ f xbar := by
        apply le_of_tendsto (hfa.add hda)
        exact Eventually.of_forall (fun k => by
          have := hbound (r k)
          have hp : 0 ≤ ((r k : ℝ)+1) * Metric.infDist (G (x (r k))) K ^ 2 := by positivity
          linarith)
      have hae : a = xbar := by
        have hmin := hloc a haB haf
        have hn : ‖a-xbar‖ = 0 := by nlinarith [norm_nonneg (a-xbar)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hn)
      subst a
      have hpen : Tendsto (fun k => ((r k : ℝ)+1) * Metric.infDist (G (x (r k))) K ^ 2)
          atTop (𝓝 0) := by
        have hc : Tendsto (fun _ : ℕ => f xbar) atTop (𝓝 (f xbar)) := tendsto_const_nhds
        have hu := hc.sub hfa
        simp only [sub_self] at hu
        apply squeeze_zero (fun k => by positivity) (fun k => ?_) hu
        have := hbound (r k)
        nlinarith [sq_nonneg ‖x (r k)-xbar‖]
      let z : ℕ → E := fun k => proj K (G (x (r k)))
      let Λ : ℕ → E := fun k => (2 * ((r k : ℝ)+1)) • (G (x (r k))-z k)
      have hΛ (k : ℕ) : Λ k ∈ polarCone K := by
        intro u hu
        dsimp [Λ]
        rw [inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ((hdecomp _).1 u hu)
      have hint : ∀ᶠ k in atTop, x (r k) ∈ Metric.ball xbar δ :=
        hxa.eventually (Metric.ball_mem_nhds _ hδ)
      have hstat : ∀ᶠ k in atTop,
          gradient f (x (r k)) + adjD G (x (r k)) (Λ k) = -(2 : ℝ) • (x (r k)-xbar) := by
        filter_upwards [hint] with k hk
        let q := x (r k)
        let c : ℝ := (r k : ℝ)+1
        let H : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
          f y + ‖y-xbar‖^2 + c * ‖G y-z k‖^2
        have hHeq : H q = F (r k) q := by
          dsimp [H, F, q, c, z]
          rw [(hdecomp _).2.2.2]
        have hHmin : IsMinOn H B q := by
          intro y hy
          calc
            H q = F (r k) q := hHeq
            _ ≤ F (r k) y := hxmin (r k) hy
            _ ≤ H y := by
              dsimp [F, H, c]
              have hd : Metric.infDist (G y) K ≤ ‖G y-z k‖ := by
                simpa only [dist_eq_norm] using
                  (Metric.infDist_le_dist_of_mem (hspec K hK.2.1 hK.1 (G q)).1 (x := G y))
              have hd0 := Metric.infDist_nonneg (x := G y) (s := K)
              gcongr
        have hHlocal : IsLocalMin H q := hHmin.isLocalMin
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hk) Metric.ball_subset_closedBall)
        have hdf := (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt (x := q)
        have hdq := ((hasFDerivAt_id q).sub_const xbar).norm_sq
        have hdG := (((hG.differentiable (by norm_num)).differentiableAt (x := q)).hasFDerivAt.sub_const (z k)).norm_sq
        have hdH := (hdf.add hdq).add (hdG.const_mul c)
        have hzeroD := hHlocal.hasFDerivAt_eq_zero hdH
        have hv (v : EuclideanSpace ℝ (Fin n)) :
            ⟪gradient f q + adjD G q (Λ k) + (2 : ℝ) • (q-xbar), v⟫_ℝ = 0 := by
          have he := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) hzeroD
          have hg : (fderiv ℝ f q) v = ⟪gradient f q,v⟫_ℝ := by
            rw [← toDual_gradient]
            rfl
          simp only [add_apply, smul_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
            zero_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul] at he
          dsimp [adjD]
          rw [inner_add_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_smul_left]
          dsimp [Λ, c, q, z] at *
          rw [inner_smul_left]
          simp only [map_mul, map_ofNat, starRingEnd_apply, star_trivial] at *
          nlinarith only [he, hg]
        have hzv : gradient f q + adjD G q (Λ k) + (2 : ℝ) • (q-xbar) = 0 :=
          (ext_inner_right ℝ (fun v => by simpa using hv v))
        change gradient f q + adjD G q (Λ k) = -(2 : ℝ) • (q-xbar)
        simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hzv
      have hstation : Tendsto (fun k => gradient f (x (r k)) + adjD G (x (r k)) (Λ k)) atTop (𝓝 0) := by
        have ht := (hxa.sub (tendsto_const_nhds (x := xbar))).const_smul (-(2 : ℝ))
        simp only [sub_self, smul_zero] at ht
        exact ht.congr' (Filter.Eventually.mono hstat (fun k hk => hk.symm))
      refine ⟨hfeas, x ∘ r, Λ, hΛ, hxa, hstation, ?_, ?_⟩
      · have he : (fun k => ⟪Λ k, proj K (G (x (r k)))⟫_ℝ) = (fun _ : ℕ => (0 : ℝ)) := by
          funext k
          dsimp [Λ, z]
          rw [inner_smul_left, (hdecomp _).2.1, mul_zero]
        simpa only [Function.comp_apply, he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      · have he (k : ℕ) : ⟪Λ k, proj (polarCone K) (G (x (r k)))⟫_ℝ =
            2 * (((r k : ℝ)+1) * Metric.infDist (G (x (r k))) K ^ 2) := by
          dsimp [Λ, z]
          rw [(hdecomp _).2.2.1, inner_smul_left, real_inner_self_eq_norm_sq, (hdecomp _).2.2.2]
          simp only [starRingEnd_apply, star_trivial]
          ring
        simpa only [Function.comp_apply, he, mul_zero] using hpen.const_mul 2
