-- Prove2me | solution 1 for RockafellianRelax.Supplement.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:27:22.780402+00:00
-- url     : https://prove2.me/submissions/a13babc6-14c5-4da6-88d3-e02200dc3b64

import Mathlib
import Definitions.hex_1d.hex_84.Def_PerspEpi_SeqEpiConv
import Definitions.hex_fd.hex_57.Def_WassersteinDRO_ConvexLossP1_IsConvexExt
import Definitions.hex_a0.hex_3b.Def_RockafellianRelax_IsExact
import Definitions.hex_59.hex_dc.Def_RockafellianRelax_IsStrictlyExact
import Definitions.hex_55.hex_cb.Def_RockafellianRelax_argmin
import Definitions.hex_3e.hex_c8.Def_RockafellianRelax_Supplement_IsProper
import Definitions.hex_3b.hex_d8.Def_RockafellianRelax_Supplement_jointEuclid
import Definitions.hex_0f.hex_a0.Def_RockafellianRelax_Supplement_subdiff
import Definitions.hex_2f.hex_de.Def_RockafellianRelax_Supplement_subdiffGraph
import Definitions.hex_d2.hex_3e.Def_RockafellianRelax_Supplement_outerLimit
open Filter Topology

open RockafellianRelax
open RockafellianRelax.Supplement

/-- **Theorem 5.2 (convergence to first-order optimality condition).** Royset, Chen & Eckstrand, arXiv:2204.04762v4, Theorem 5.2, pp.24–25:
"For the problem of minimizing a proper function φ : ℝⁿ → R̄, suppose that yν → ȳ, εν ↘ 0, and
f : ℝᵐ × ℝⁿ → R̄ is an exact Rockafellian supported by ȳ ∈ ℝᵐ. If the functions
{fν : ℝᵐ × ℝⁿ → R̄, ν ∈ ℕ} satisfy the property LimOut(gph ∂fν) ⊂ gph ∂f (5.1) and (uν, xν) solves
(yν, 0) ∈ ∂fν(u, x) with tolerance εν, i.e., dist((yν, 0), ∂fν(uν, xν)) ≤ εν, then every cluster
point of {(uν, xν), ν ∈ ℕ} satisfies the necessary first-order optimality condition in Theorem 5.1.
Under the additional assumptions that {fν, ν ∈ ℕ} are strictly limit-exact Rockafellians with f
being their limit and each fν being proper, lsc, convex, then (5.1) holds automatically and every
cluster point (û, x̂) of {(uν, xν), ν ∈ ℕ} satisfies û = 0 and x̂ ∈ argmin_x φ(x)."

Conjuncts: (1) under (5.1) and the tolerance condition, `(ȳ, 0) ∈ ∂f(û, x̂)` at every cluster point;
(2) under the additional assumptions (5.1) holds; (3) under the additional assumptions and the
tolerance condition, without assuming (5.1), `û = 0` and `x̂ ∈ argmin φ`.

**Formalization Note.** "Satisfies the condition in Theorem 5.1" is read as `(ȳ, 0) ∈ ∂f(û, x̂)`
(p.24, the paragraph before the theorem). "Strictly limit-exact with f being their limit" is read
as `f` strictly exact, supported by the same `ȳ`, and `fν` epi-converging to `f`. `εν ↘ 0` is
relaxed to `εν ≥ 0 ∧ εν → 0`, as in the published Theorem 3.7. `dist` is Euclidean on `ℝ^{m+n}`
and `⊤` on `∅`, so the tolerance condition forces `∂fν(uν, xν)` to be nonempty. A cluster point is
`MapClusterPt`, and `ν` runs over Lean's `ℕ` from `0`. -/
theorem solution {m n : ℕ} (φ : (Fin n → ℝ) → EReal) (hφ : IsProper φ)
    (f : (Fin m → ℝ) × (Fin n → ℝ) → EReal) (ybar : Fin m → ℝ) (hex : IsExact f φ ybar)
    (F : ℕ → (Fin m → ℝ) × (Fin n → ℝ) → EReal) :
    (∀ (y : ℕ → Fin m → ℝ) (ε : ℕ → ℝ) (z : ℕ → (Fin m → ℝ) × (Fin n → ℝ)),
      Tendsto y atTop (𝓝 ybar) → (∀ ν, 0 ≤ ε ν) → Tendsto ε atTop (𝓝 0) →
      outerLimit (fun ν => subdiffGraph (F ν)) ⊆ subdiffGraph f →
      (∀ ν, Metric.infEDist (jointEuclid (y ν, (0 : Fin n → ℝ)))
        (jointEuclid '' subdiff (F ν) (z ν)) ≤ ENNReal.ofReal (ε ν)) →
      ∀ zhat : (Fin m → ℝ) × (Fin n → ℝ), MapClusterPt zhat atTop z →
        (ybar, (0 : Fin n → ℝ)) ∈ subdiff f zhat) ∧
    (IsStrictlyExact f φ ybar → PerspEpi.SeqEpiConv F f →
      (∀ ν, IsProper (F ν)) → (∀ ν, LowerSemicontinuous (F ν)) →
      (∀ ν, WassersteinDRO.ConvexLossP1.IsConvexExt (F ν)) →
      outerLimit (fun ν => subdiffGraph (F ν)) ⊆ subdiffGraph f ∧
        ∀ (y : ℕ → Fin m → ℝ) (ε : ℕ → ℝ) (z : ℕ → (Fin m → ℝ) × (Fin n → ℝ)),
          Tendsto y atTop (𝓝 ybar) → (∀ ν, 0 ≤ ε ν) → Tendsto ε atTop (𝓝 0) →
          (∀ ν, Metric.infEDist (jointEuclid (y ν, (0 : Fin n → ℝ)))
            (jointEuclid '' subdiff (F ν) (z ν)) ≤ ENNReal.ofReal (ε ν)) →
          ∀ zhat : (Fin m → ℝ) × (Fin n → ℝ), MapClusterPt zhat atTop z →
            zhat.1 = 0 ∧ zhat.2 ∈ argmin φ) := by
              have hJc : Continuous (jointEuclid : (Fin m → ℝ) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin m ⊕ Fin n)) := by
                have : (jointEuclid : (Fin m → ℝ) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin m ⊕ Fin n)) = fun p => WithLp.toLp 2 (Sum.elim p.1 p.2) := by
                  funext p; rfl
                rw [this]
                exact (PiLp.continuous_toLp 2 _).comp (by
                  apply continuous_pi; intro i; cases i <;> simp <;> fun_prop)
              have hJsc : Continuous (jointEuclid.symm : EuclideanSpace ℝ (Fin m ⊕ Fin n) → (Fin m → ℝ) × (Fin n → ℝ)) := by
                have : (jointEuclid.symm : EuclideanSpace ℝ (Fin m ⊕ Fin n) → (Fin m → ℝ) × (Fin n → ℝ)) = fun e => (fun i => e (Sum.inl i), fun i => e (Sum.inr i)) := by
                  funext e; rfl
                rw [this]
                apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> fun_prop
              have hJadd : ∀ a b : (Fin m → ℝ) × (Fin n → ℝ), jointEuclid (a + b) = jointEuclid a + jointEuclid b := by
                intro a b; ext i; cases i <;> simp [jointEuclid, Equiv.sumArrowEquivProdArrow]
              have hJsmul : ∀ (c : ℝ) (a : (Fin m → ℝ) × (Fin n → ℝ)), jointEuclid (c • a) = c • jointEuclid a := by
                intro c a; ext i; cases i <;> simp [jointEuclid, Equiv.sumArrowEquivProdArrow]
              have hJsub : ∀ a b : (Fin m → ℝ) × (Fin n → ℝ), jointEuclid (a - b) = jointEuclid a - jointEuclid b := by
                intro a b; ext i; cases i <;> simp [jointEuclid, Equiv.sumArrowEquivProdArrow]
              have hinner : ∀ (y : Fin m → ℝ) (p : (Fin m → ℝ) × (Fin n → ℝ)),
                  inner ℝ (jointEuclid (y, (0 : Fin n → ℝ))) (jointEuclid p) = y ⬝ᵥ p.1 := by
                intro y p
                simp [jointEuclid, Equiv.sumArrowEquivProdArrow, PiLp.inner_apply, Fintype.sum_sum_type, dotProduct, mul_comm]
              have hJsadd : ∀ a b : EuclideanSpace ℝ (Fin m ⊕ Fin n), jointEuclid.symm (a + b) = jointEuclid.symm a + jointEuclid.symm b := by
                intro a b; apply jointEuclid.injective; rw [hJadd]; simp only [Equiv.apply_symm_apply]
              have hJssmul : ∀ (c : ℝ) (a : EuclideanSpace ℝ (Fin m ⊕ Fin n)), jointEuclid.symm (c • a) = c • jointEuclid.symm a := by
                intro c a; apply jointEuclid.injective; rw [hJsmul]; simp only [Equiv.apply_symm_apply]
              -- convex regular subgradient gives global inequality
              have hC1 : ∀ G : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EReal,
                  Convex ℝ {q : EuclideanSpace ℝ (Fin m ⊕ Fin n) × ℝ | G q.1 ≤ (q.2 : EReal)} → (∀ e, G e ≠ ⊥) →
                  ∀ x v, NonconvexSplitting.Shared.IsRegularSubgrad G x v → ∀ w,
                    G x + ((inner ℝ v (w - x) : ℝ) : EReal) ≤ G w := by
                intro G hG hb x v ⟨hxt, hreg⟩ w
                rcases eq_or_ne (G w) ⊤ with hw | hw
                · rw [hw]; exact le_top
                obtain ⟨a, ha⟩ : ∃ a : ℝ, G x = a := ⟨(G x).toReal, (EReal.coe_toReal hxt (hb x)).symm⟩
                obtain ⟨b, hb'⟩ : ∃ b : ℝ, G w = b := ⟨(G w).toReal, (EReal.coe_toReal hw (hb w)).symm⟩
                rw [ha, hb', ← EReal.coe_add, EReal.coe_le_coe_iff]
                have key : ∀ ε : ℝ, 0 < ε → inner ℝ v (w - x) - ε * ‖w - x‖ ≤ b - a := by
                  intro ε hε
                  have hev := hreg ε hε
                  have htend : Tendsto (fun t : ℝ => x + t • (w - x)) (𝓝[>] 0) (𝓝 x) := by
                    have : Tendsto (fun t : ℝ => x + t • (w - x)) (𝓝 0) (𝓝 x) := by
                      have hc : Continuous (fun t : ℝ => x + t • (w - x)) := by fun_prop
                      simpa using hc.tendsto 0
                    exact this.mono_left nhdsWithin_le_nhds
                  obtain ⟨t, h1, h2⟩ := ((htend.eventually hev).and (Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1))).exists
                  obtain ⟨ht0, ht1⟩ := h2
                  have hmem := hG (show (x, a) ∈ {q : EuclideanSpace ℝ (Fin m ⊕ Fin n) × ℝ | G q.1 ≤ (q.2 : EReal)} from ha.le)
                    (show (w, b) ∈ {q : EuclideanSpace ℝ (Fin m ⊕ Fin n) × ℝ | G q.1 ≤ (q.2 : EReal)} from hb'.le)
                    (show (0:ℝ) ≤ 1 - t by linarith) ht0.le (by ring)
                  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hmem
                  have heq : (1 - t) • x + t • w = x + t • (w - x) := by
                    rw [sub_smul, smul_sub, one_smul]; abel
                  rw [heq] at hmem
                  have h3 := le_trans h1 hmem
                  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, ha,
                    ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
                  have h4 : t * (inner ℝ v (w - x) - ε * ‖w - x‖) ≤ t * (b - a) := by nlinarith
                  exact le_of_mul_le_mul_left h4 ht0
                by_contra hcon
                push Not at hcon
                set N := ‖w - x‖
                have hN : 0 ≤ N := norm_nonneg _
                set D := inner ℝ v (w - x) - (b - a)
                have hD : 0 < D := by simp only [D]; linarith
                have := key (D / (2 * (N + 1))) (by positivity)
                have h5 : D / (2 * (N + 1)) * N ≤ D / 2 := by
                  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                  nlinarith
                simp only [D] at h5 this
                linarith
              have hC2 : ∀ G : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EReal,
                  Convex ℝ {q : EuclideanSpace ℝ (Fin m ⊕ Fin n) × ℝ | G q.1 ≤ (q.2 : EReal)} → (∀ e, G e ≠ ⊥) →
                  ∀ x v, v ∈ NonconvexSplitting.Shared.LimitingSubdiff G x → ∀ w,
                    G x + ((inner ℝ v (w - x) : ℝ) : EReal) ≤ G w := by
                intro G hG hb x v ⟨hxt, xs, vs, hxs, hfx, hvs, hreg⟩ w
                have h1 : ∀ t, G (xs t) + ((inner ℝ (vs t) (w - xs t) : ℝ) : EReal) ≤ G w :=
                  fun t => hC1 G hG hb _ _ (hreg t) w
                have hc : Tendsto (fun t => ((inner ℝ (vs t) (w - xs t) : ℝ) : EReal)) atTop
                    (𝓝 ((inner ℝ v (w - x) : ℝ) : EReal)) :=
                  (continuous_coe_real_ereal.tendsto _).comp (hvs.inner (tendsto_const_nhds.sub hxs))
                have hlim : Tendsto (fun t => G (xs t) + ((inner ℝ (vs t) (w - xs t) : ℝ) : EReal)) atTop
                    (𝓝 (G x + ((inner ℝ v (w - x) : ℝ) : EReal))) :=
                  (EReal.continuousAt_add (p := (G x, ((inner ℝ v (w - x) : ℝ) : EReal)))
                    (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).tendsto.comp (hfx.prodMk_nhds hc)
                exact le_of_tendsto' hlim h1
              -- extend a subsequence to a full sequence
              have hsubseq : ∀ (k : ℕ → ℕ) (zs : ℕ → (Fin m → ℝ) × (Fin n → ℝ)) (z : (Fin m → ℝ) × (Fin n → ℝ)),
                  StrictMono k → Tendsto zs atTop (𝓝 z) →
                  ∃ xs : ℕ → (Fin m → ℝ) × (Fin n → ℝ), Tendsto xs atTop (𝓝 z) ∧ ∀ j, xs (k j) = zs j := by
                intro k zs z hk hz
                classical
                have hex : ∀ ν, ∃ j, ν ≤ k j := fun ν => ⟨ν, hk.id_le ν⟩
                refine ⟨fun ν => zs (Nat.find (hex ν)), hz.comp ?_, ?_⟩
                · refine tendsto_atTop_atTop.2 fun J => ⟨k J + 1, fun ν hν => ?_⟩
                  by_contra hlt
                  push Not at hlt
                  have h1 := hk hlt
                  have h2 := Nat.find_spec (hex ν)
                  omega
                · intro j
                  show zs (Nat.find (hex (k j))) = zs j
                  congr 1
                  apply le_antisymm (Nat.find_min' (hex (k j)) le_rfl)
                  by_contra hlt
                  push Not at hlt
                  have h1 := hk hlt
                  have h2 := Nat.find_spec (hex (k j))
                  omega
              -- selection of approximate subgradients
              have hA : ∀ (y : ℕ → Fin m → ℝ) (ε : ℕ → ℝ) (z : ℕ → (Fin m → ℝ) × (Fin n → ℝ)),
                  Tendsto y atTop (𝓝 ybar) → (∀ ν, 0 ≤ ε ν) → Tendsto ε atTop (𝓝 0) →
                  (∀ ν, Metric.infEDist (jointEuclid (y ν, (0 : Fin n → ℝ)))
                    (jointEuclid '' subdiff (F ν) (z ν)) ≤ ENNReal.ofReal (ε ν)) →
                  ∀ zhat : (Fin m → ℝ) × (Fin n → ℝ), MapClusterPt zhat atTop z →
                  ∃ k : ℕ → ℕ, ∃ vs : ℕ → (Fin m → ℝ) × (Fin n → ℝ), StrictMono k ∧
                    (∀ j, vs j ∈ subdiff (F (k j)) (z (k j))) ∧ Tendsto (fun j => z (k j)) atTop (𝓝 zhat) ∧
                    Tendsto vs atTop (𝓝 (ybar, (0 : Fin n → ℝ))) := by
                intro y ε z hy hε0 hε hdist zhat hcl
                have hch : ∀ ν, ∃ v ∈ subdiff (F ν) (z ν),
                    dist (jointEuclid (y ν, (0 : Fin n → ℝ))) (jointEuclid v) < ε ν + 1 / ((ν : ℝ) + 1) := by
                  intro ν
                  have hpos : (0 : ℝ) < 1 / ((ν : ℝ) + 1) := by positivity
                  have hlt : Metric.infEDist (jointEuclid (y ν, (0 : Fin n → ℝ)))
                      (jointEuclid '' subdiff (F ν) (z ν)) < ENNReal.ofReal (ε ν + 1 / ((ν : ℝ) + 1)) :=
                    lt_of_le_of_lt (hdist ν) ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hε0 ν])).2 (by linarith))
                  obtain ⟨p, ⟨v, hv, rfl⟩, hp⟩ := Metric.infEDist_lt_iff.1 hlt
                  refine ⟨v, hv, ?_⟩
                  rw [edist_dist] at hp
                  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hε0 ν])).1 hp
                choose v hv hvd using hch
                have hvt : Tendsto v atTop (𝓝 (ybar, (0 : Fin n → ℝ))) := by
                  have hJv : Tendsto (fun ν => jointEuclid (v ν)) atTop (𝓝 (jointEuclid (ybar, (0 : Fin n → ℝ)))) := by
                    have h1 : Tendsto (fun ν => jointEuclid (y ν, (0 : Fin n → ℝ))) atTop
                        (𝓝 (jointEuclid (ybar, (0 : Fin n → ℝ)))) :=
                      (hJc.tendsto _).comp (hy.prodMk_nhds tendsto_const_nhds)
                    have h0 : Tendsto (fun ν : ℕ => ε ν + 1 / ((ν : ℝ) + 1)) atTop (𝓝 0) := by
                      simpa using hε.add tendsto_one_div_add_atTop_nhds_zero_nat
                    have h2 : Tendsto (fun ν => dist (jointEuclid (v ν)) (jointEuclid (y ν, (0 : Fin n → ℝ)))) atTop (𝓝 0) :=
                      squeeze_zero (fun _ => dist_nonneg) (fun ν => by rw [dist_comm]; exact (hvd ν).le) h0
                    rw [tendsto_iff_dist_tendsto_zero] at h1 ⊢
                    exact squeeze_zero (fun _ => dist_nonneg) (fun ν => dist_triangle _ (jointEuclid (y ν, (0 : Fin n → ℝ))) _)
                      (by simpa using h2.add h1)
                  have := (hJsc.tendsto _).comp hJv
                  simpa [Function.comp_def] using this
                obtain ⟨k, hk, hzk⟩ := hcl.tendsto_subseq
                exact ⟨k, v ∘ k, hk, fun j => hv (k j), hzk, hvt.comp hk.tendsto_atTop⟩
              refine ⟨?_, ?_⟩
              · intro y ε z hy hε0 hε hsub hdist zhat hcl
                obtain ⟨k, vs, hk, hvs, hzk, hvt⟩ := hA y ε z hy hε0 hε hdist zhat hcl
                have hmem : (zhat, (ybar, (0 : Fin n → ℝ))) ∈ outerLimit (fun ν => subdiffGraph (F ν)) :=
                  ⟨k, fun j => (z (k j), vs j), hk, fun j => hvs j, hzk.prodMk_nhds hvt⟩
                exact hsub hmem
              · intro hstrict hepi hprop hlsc hconv
                have hnb : ∀ p, f p ≠ ⊥ := by
                  rintro ⟨u, x⟩
                  by_cases hu : u = 0
                  · subst hu; rw [hstrict.1 x]; exact hφ.2 x
                  · exact ne_bot_of_gt (lt_of_lt_of_le (hstrict.2 u hu) (iInf_le (fun x => f (u, x)) x))
                have hconvE : ∀ ν, Convex ℝ {q : EuclideanSpace ℝ (Fin m ⊕ Fin n) × ℝ |
                    F ν (jointEuclid.symm q.1) ≤ (q.2 : EReal)} := by
                  intro ν
                  have : {q : EuclideanSpace ℝ (Fin m ⊕ Fin n) × ℝ | F ν (jointEuclid.symm q.1) ≤ (q.2 : EReal)} =
                      (fun q : EuclideanSpace ℝ (Fin m ⊕ Fin n) × ℝ => (jointEuclid.symm q.1, q.2)) ⁻¹'
                        {q : ((Fin m → ℝ) × (Fin n → ℝ)) × ℝ | F ν q.1 ≤ (q.2 : EReal)} := rfl
                  rw [this]
                  exact (hconv ν).is_linear_preimage ⟨fun a b => by simp [hJsadd], fun c a => by simp [hJssmul]⟩
                have hB : ∀ (k : ℕ → ℕ) (zs vs : ℕ → (Fin m → ℝ) × (Fin n → ℝ)) (z v : (Fin m → ℝ) × (Fin n → ℝ)),
                    StrictMono k → (∀ j, vs j ∈ subdiff (F (k j)) (zs j)) → Tendsto zs atTop (𝓝 z) →
                    Tendsto vs atTop (𝓝 v) → ∀ w,
                      f z + ((inner ℝ (jointEuclid v) (jointEuclid w - jointEuclid z) : ℝ) : EReal) ≤ f w := by
                  intro k zs vs z v hk hvs hzs hvv w
                  obtain ⟨ws, hws, hlimsup⟩ := (hepi w).2
                  obtain ⟨xs, hxs, hxsk⟩ := hsubseq k zs z hk hzs
                  have hliminf := (hepi z).1 xs hxs
                  by_contra hcon
                  push Not at hcon
                  set c := inner ℝ (jointEuclid v) (jointEuclid w - jointEuclid z) with hc
                  obtain ⟨α, hα1, hα2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
                  obtain ⟨β, hβ1, hβ2⟩ := EReal.lt_iff_exists_real_btwn.1 hα2
                  have hαβ : α < β := EReal.coe_lt_coe_iff.1 hβ1
                  set δ := (β - α) / 3 with hδ
                  have hδpos : 0 < δ := by simp only [hδ]; linarith
                  have hfz0 : ((β - c : ℝ) : EReal) < f z := by
                    rcases eq_or_ne (f z) ⊤ with h | h
                    · rw [h]; exact EReal.coe_lt_top _
                    have h' := hnb z
                    rw [← EReal.coe_toReal h h'] at hβ2 ⊢
                    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hβ2
                    rw [EReal.coe_lt_coe_iff]; linarith
                  have hfz : ((β - c - δ : ℝ) : EReal) < f z :=
                    lt_trans (EReal.coe_lt_coe_iff.2 (by linarith)) hfz0
                  have e1 : ∀ᶠ j in atTop, ((β - c - δ : ℝ) : EReal) < F (k j) (zs j) := by
                    have := eventually_lt_of_lt_liminf (lt_of_lt_of_le hfz hliminf)
                    filter_upwards [hk.tendsto_atTop.eventually this] with j hj
                    rwa [hxsk] at hj
                  have e2 : ∀ᶠ j in atTop, F (k j) (ws (k j)) < (α : EReal) :=
                    hk.tendsto_atTop.eventually (eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup hα1))
                  have hcj : Tendsto (fun j => inner ℝ (jointEuclid (vs j))
                      (jointEuclid (ws (k j)) - jointEuclid (zs j))) atTop (𝓝 c) :=
                    ((hJc.tendsto v).comp hvv).inner
                      (((hJc.tendsto w).comp (hws.comp hk.tendsto_atTop)).sub ((hJc.tendsto z).comp hzs))
                  have e3 : ∀ᶠ j in atTop, |inner ℝ (jointEuclid (vs j))
                      (jointEuclid (ws (k j)) - jointEuclid (zs j)) - c| < δ := by
                    have := Metric.tendsto_nhds.1 hcj δ hδpos
                    simpa [Real.dist_eq] using this
                  obtain ⟨j, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
                  have hCj := hC2 (fun e => F (k j) (jointEuclid.symm e)) (hconvE (k j))
                    (fun e => (hprop (k j)).2 _) (jointEuclid (zs j)) (jointEuclid (vs j)) (hvs j).2
                    (jointEuclid (ws (k j)))
                  simp only [Equiv.symm_apply_apply] at hCj
                  have hne1 : F (k j) (zs j) ≠ ⊥ := ne_bot_of_gt h1
                  have hne2 : F (k j) (zs j) ≠ ⊤ := by
                    intro htop
                    rw [htop, EReal.top_add_coe] at hCj
                    exact absurd (lt_of_le_of_lt hCj h2) (not_lt.2 le_top)
                  rw [← EReal.coe_toReal hne2 hne1] at h1 hCj
                  have h4 := lt_of_le_of_lt hCj h2
                  rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h4
                  rw [EReal.coe_lt_coe_iff] at h1
                  rw [abs_lt] at h3
                  linarith
                obtain ⟨x0, hx0⟩ := hφ.1
                have hfin : ∀ z v : (Fin m → ℝ) × (Fin n → ℝ),
                    (∀ w, f z + ((inner ℝ (jointEuclid v) (jointEuclid w - jointEuclid z) : ℝ) : EReal) ≤ f w) →
                    f z ≠ ⊤ := by
                  intro z v h htop
                  have := h (0, x0)
                  rw [htop, EReal.top_add_coe, hstrict.1 x0, top_le_iff] at this
                  exact hx0 this
                have hsub : outerLimit (fun ν => subdiffGraph (F ν)) ⊆ subdiffGraph f := by
                  rintro ⟨x, w⟩ ⟨k, a, hk, ha, hat⟩
                  have hB' := hB k (fun j => (a j).1) (fun j => (a j).2) x w hk ha
                    ((continuous_fst.tendsto _).comp hat) ((continuous_snd.tendsto _).comp hat)
                  have hxt := hfin x w hB'
                  show w ∈ subdiff f x
                  refine ⟨hnb x, ?_⟩
                  refine ⟨by simpa using hxt, fun _ => jointEuclid x, fun _ => jointEuclid w, tendsto_const_nhds,
                    tendsto_const_nhds, tendsto_const_nhds, fun _ => ⟨by simpa using hxt, fun ε hε => Eventually.of_forall fun e => ?_⟩⟩
                  have := hB' (jointEuclid.symm e)
                  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at this ⊢
                  refine le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)) this
                  exact sub_le_self _ (mul_nonneg hε.le (norm_nonneg _))
                refine ⟨hsub, ?_⟩
                intro y ε z hy hε0 hε hdist zhat hcl
                obtain ⟨k, vs, hk, hvs, hzk, hvt⟩ := hA y ε z hy hε0 hε hdist zhat hcl
                have hB' := hB k (fun j => z (k j)) vs zhat (ybar, 0) hk hvs hzk hvt
                have hzt := hfin zhat _ hB'
                have hH : ∀ w : (Fin m → ℝ) × (Fin n → ℝ), f zhat + ((ybar ⬝ᵥ (w.1 - zhat.1) : ℝ) : EReal) ≤ f w := by
                  intro w
                  have := hB' w
                  rw [← hJsub, hinner] at this
                  simpa using this
                obtain ⟨a, ha⟩ : ∃ a : ℝ, f zhat = a := ⟨(f zhat).toReal, (EReal.coe_toReal hzt (hnb zhat)).symm⟩
                have hmin0 : f zhat + ((ybar ⬝ᵥ (0 - zhat.1) : ℝ) : EReal) ≤ RockafellianRelax.minValue f 0 :=
                  le_iInf fun x => by simpa using hH (0, x)
                have hu : zhat.1 = 0 := by
                  by_contra hu
                  have h1 := hstrict.2 zhat.1 hu
                  have h2 : RockafellianRelax.minValue f zhat.1 ≤ f zhat := iInf_le (fun x => f (zhat.1, x)) zhat.2
                  have h3 := add_le_add hmin0 (le_refl ((ybar ⬝ᵥ zhat.1 : ℝ) : EReal))
                  have h4 := lt_of_le_of_lt h3 (lt_of_lt_of_le h1 h2)
                  rw [ha, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h4
                  simp [dotProduct_sub] at h4
                have hfz : f zhat = φ zhat.2 := by rw [← hstrict.1 zhat.2, ← hu]
                refine ⟨hu, ?_⟩
                show zhat.2 ∈ RockafellianRelax.epsArgmin φ 0
                refine ⟨?_, ?_⟩
                · show φ zhat.2 ≠ ⊤
                  rw [← hfz]; exact hzt
                · rw [EReal.coe_zero, add_zero]
                  refine le_iInf fun x => ?_
                  rw [← hfz, ← hstrict.1 x]
                  have := hH (0, x)
                  simpa [hu] using this
