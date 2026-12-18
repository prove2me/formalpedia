-- Prove2me | solution 1 for ProperEqExtensive.T57.exactPE_polymatrix_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:49:28.08329+00:00
-- url     : https://prove2.me/submissions/d762b6ee-cfe0-4531-9930-7f8869543ab4

import Mathlib
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2
import Theorems.hex_bd.hex_7b.Thm_ProperEqExtensive_T57_lemma_4_1_exists
import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg
open Filter Topology Polynomial
namespace ProperEqExtensive.T57.RatH
theorem rat_ratfun_limit (N Q : ℚ[X]) (hQ : Q ≠ 0) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (htne : ∀ k, t k ≠ 0) (M : ℝ) (hb : ∀ k, |aeval (t k) N / aeval (t k) Q| ≤ M) :
    ∃ r : ℚ, Tendsto (fun k => aeval (t k) N / aeval (t k) Q) atTop (𝓝 (r : ℝ)) := by
  by_cases hN : N = 0
  · exact ⟨0, by simp [hN]⟩
  obtain ⟨N0, hNe, hN0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd N hN 0
  obtain ⟨Q0, hQe, hQ0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 0
  set a := rootMultiplicity 0 N
  set b := rootMultiplicity 0 Q
  rw [dvd_iff_isRoot, IsRoot.def] at hN0 hQ0
  simp only [map_zero, sub_zero] at hNe hQe
  have hev : ∀ (p : ℚ[X]), Tendsto (fun k => aeval (t k) p) atTop (𝓝 ((p.eval 0 : ℚ) : ℝ)) := by
    intro p
    have h := ((Polynomial.continuous_aeval (A := ℝ) p).tendsto 0).comp ht
    have h0 : (aeval (0 : ℝ) p) = ((p.eval 0 : ℚ) : ℝ) := by
      have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (0 : ℚ) p
      simpa using this
    rw [h0] at h
    exact h
  set c : ℚ := N0.eval 0 / Q0.eval 0
  have hf : Tendsto (fun k => aeval (t k) N0 / aeval (t k) Q0) atTop (𝓝 (c : ℝ)) := by
    have := (hev N0).div (hev Q0) (by exact_mod_cast hQ0)
    convert this using 2 <;> first | rfl | exact Rat.cast_div (α := ℝ) _ _
  have hQ0ev : ∀ᶠ k in atTop, aeval (t k) Q0 ≠ 0 :=
    (hev Q0).eventually_ne (by exact_mod_cast hQ0)
  have hcne : (c : ℝ) ≠ 0 := by
    simp only [c]; push_cast
    exact div_ne_zero (by exact_mod_cast hN0) (by exact_mod_cast hQ0)
  have hrat : ∀ k, aeval (t k) N / aeval (t k) Q =
      t k ^ a * aeval (t k) N0 / (t k ^ b * aeval (t k) Q0) := by
    intro k
    conv_lhs => rw [hNe, hQe]
    simp [map_mul, map_pow]
  rcases le_or_gt b a with hab | hab
  · refine ⟨(0 : ℚ) ^ (a - b) * c, ?_⟩
    have hlim : Tendsto (fun k => t k ^ (a - b) * (aeval (t k) N0 / aeval (t k) Q0)) atTop
        (𝓝 (((0 : ℚ) ^ (a - b) * c : ℚ) : ℝ)) := by
      push_cast
      exact (ht.pow (a - b)).mul hf
    refine hlim.congr' (hQ0ev.mono fun k hk => ?_)
    show _ = aeval (t k) N / aeval (t k) Q
    rw [hrat k]
    have htk := htne k
    have : t k ^ a = t k ^ (a - b) * t k ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
    rw [this]
    field_simp
  · exfalso
    have h1 : Tendsto (fun k => aeval (t k) N / aeval (t k) Q * t k ^ (b - a)) atTop
        (𝓝 (c : ℝ)) := by
      refine hf.congr' (hQ0ev.mono fun k hk => ?_)
      show _ = aeval (t k) N / aeval (t k) Q * t k ^ (b - a)
      rw [hrat k]
      have htk := htne k
      have : t k ^ b = t k ^ a * t k ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
      rw [this]
      field_simp
    have h2 : Tendsto (fun k => aeval (t k) N / aeval (t k) Q * t k ^ (b - a)) atTop (𝓝 0) := by
      have hz : Tendsto (fun k => M * |t k| ^ (b - a)) atTop (𝓝 0) := by
        have := ((ht.abs).pow (b - a)).const_mul M
        simpa [Nat.sub_ne_zero_of_lt hab] using this
      refine squeeze_zero_norm (fun k => ?_) hz
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (hb k) (by positivity)
    exact hcne (tendsto_nhds_unique h1 h2)
variable {ι R : Type} [Fintype ι] [Fintype R]
def poly (A : R → ι → ℝ) (β : R → ℝ) : Set (ι → ℝ) := {z | ∀ r, ∑ c, A r c * z c ≤ β r}
theorem rat_vertex (A : R → ι → ℝ) (β : R → ℝ) (hne : (poly A β).Nonempty) (M : ℝ)
    (hbdd : ∀ z ∈ poly A β, ∀ c, |z c| ≤ M) :
    ∃ z ∈ poly A β, ∀ v : ι → ℝ,
      (∀ r, ∑ c, A r c * z c = β r → ∑ c, A r c * v c = 0) → v = 0 := by
  have hclosed : IsClosed (poly A β) := by
    have : poly A β = ⋂ r, {z : ι → ℝ | ∑ c, A r c * z c ≤ β r} := by ext; simp [poly]
    rw [this]
    exact isClosed_iInter fun r => isClosed_le (by fun_prop) continuous_const
  have hconv : Convex ℝ (poly A β) := by
    intro x hx y hy a b ha hb hab r
    have e : ∑ c, A r c * (a • x + b • y) c = a * ∑ c, A r c * x c + b * ∑ c, A r c * y c := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (hx r) ha
    have h2 := mul_le_mul_of_nonneg_left (hy r) hb
    have h3 : a * β r + b * β r = β r := by rw [← add_mul, hab, one_mul]
    linarith
  have hcpt : IsCompact (poly A β) := by
    apply Metric.isCompact_of_isClosed_isBounded hclosed
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := max M 0)).subset ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro c
    rw [Real.norm_eq_abs]
    exact (hbdd z hz c).trans (le_max_left _ _)
  obtain ⟨z, hz⟩ := hcpt.extremePoints_nonempty hne
  rw [mem_extremePoints] at hz
  refine ⟨z, hz.1, fun v hv => ?_⟩
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), z + s • v ∈ poly A β ∧ z - s • v ∈ poly A β := by
    have hall : ∀ r, ∀ᶠ s in 𝓝 (0 : ℝ),
        ∑ c, A r c * (z + s • v) c ≤ β r ∧ ∑ c, A r c * (z - s • v) c ≤ β r := by
      intro r
      have e1 : ∀ s : ℝ, ∑ c, A r c * (z + s • v) c = ∑ c, A r c * z c + s * ∑ c, A r c * v c := by
        intro s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
      have e2 : ∀ s : ℝ, ∑ c, A r c * (z - s • v) c = ∑ c, A r c * z c - s * ∑ c, A r c * v c := by
        intro s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
      simp only [e1, e2]
      rcases (hz.1 r).lt_or_eq with hlt | heq
      · have h1 : Tendsto (fun s : ℝ => ∑ c, A r c * z c + s * ∑ c, A r c * v c) (𝓝 0)
            (𝓝 (∑ c, A r c * z c)) := by
          have := ((continuous_id.mul continuous_const).tendsto (0:ℝ)).const_add
            (∑ c, A r c * z c) (f := fun s : ℝ => s * ∑ c, A r c * v c)
          simpa using this
        have h2 : Tendsto (fun s : ℝ => ∑ c, A r c * z c - s * ∑ c, A r c * v c) (𝓝 0)
            (𝓝 (∑ c, A r c * z c)) := by
          have := (tendsto_const_nhds (x := ∑ c, A r c * z c)).sub
            ((continuous_id.mul continuous_const).tendsto (0:ℝ) (f := fun s : ℝ => s * ∑ c, A r c * v c))
          simpa using this
        exact ((h1.eventually (gt_mem_nhds hlt)).and (h2.eventually (gt_mem_nhds hlt))).mono
          fun s hs => ⟨hs.1.le, hs.2.le⟩
      · exact Eventually.of_forall fun s => by rw [hv r heq]; simp [heq]
    exact (eventually_all.2 hall).mono fun s hs => ⟨fun r => (hs r).1, fun r => (hs r).2⟩
  obtain ⟨s, hs, hspos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  have hmid : z ∈ openSegment ℝ (z - s • v) (z + s • v) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
      ext c; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring⟩
  have := (hz.2 _ hs.2 _ hs.1 hmid).2
  have h0 : s • v = 0 := by
    have := congrArg (fun w => w - z) this; simpa using this
  exact (smul_eq_zero.1 h0).resolve_left (ne_of_gt hspos)
theorem rat_gram (B : Finset R) (A : R → ι → ℝ) (β : R → ℝ) (z : ι → ℝ)
    (hact : ∀ r ∈ B, ∑ c, A r c * z c = β r)
    (hker : ∀ v : ι → ℝ, (∀ r ∈ B, ∑ c, A r c * v c = 0) → v = 0) [DecidableEq ι] :
    let G : Matrix ι ι ℝ := fun c d => ∑ r ∈ B, A r c * A r d
    let h : ι → ℝ := fun c => ∑ r ∈ B, A r c * β r
    G.det ≠ 0 ∧ ∀ c, G.det * z c = (G.updateCol c h).det := by
  intro G h
  have hGz : G.mulVec z = h := by
    funext c
    simp only [Matrix.mulVec, dotProduct, G, h, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← hact r hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hdet : G.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    apply hv0
    apply hker
    have hq : ∑ r ∈ B, (∑ c, A r c * v c) ^ 2 = 0 := by
      have : ∑ c, v c * (G.mulVec v) c = ∑ r ∈ B, (∑ c, A r c * v c) ^ 2 := by
        have e1 : ∀ c, v c * (G.mulVec v) c = ∑ r ∈ B, ∑ d, A r c * v c * (A r d * v d) := by
          intro c
          simp only [Matrix.mulVec, dotProduct, G, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => by ring
        simp_rw [e1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul_sum]
      rw [← this, hGv]; simp
    intro r hr
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (∑ c, A r c * v c))).1 hq r hr
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  refine ⟨hdet, fun c => ?_⟩
  have hc : G.det • z = Matrix.cramer G h := by
    by_contra hne
    have : G.mulVec (G.det • z - Matrix.cramer G h) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hGz, Matrix.mulVec_cramer, sub_self]
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, sub_ne_zero.2 hne, this⟩)
  have := congrFun hc c
  simpa [Matrix.cramer_apply] using this
theorem rat_param_limit (a : R → ι → ℚ[X]) (b : R → ℚ[X]) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (htne : ∀ k, t k ≠ 0)
    (hfreq : ∃ᶠ k in atTop,
      (poly (fun r c => aeval (t k) (a r c)) (fun r => aeval (t k) (b r))).Nonempty)
    (M : ℝ) (hbdd : ∀ k, ∀ z ∈ poly (fun r c => aeval (t k) (a r c)) (fun r => aeval (t k) (b r)),
      ∀ c, |z c| ≤ M) :
    ∃ (q : ι → ℚ) (φ : ℕ → ℕ) (zs : ℕ → ι → ℝ), StrictMono φ ∧
      (∀ k, zs k ∈ poly (fun r c => aeval (t (φ k)) (a r c)) (fun r => aeval (t (φ k)) (b r))) ∧
      Tendsto zs atTop (𝓝 (fun c => (q c : ℝ))) := by
  classical
  let Good : ℕ → Finset R → Prop := fun k B =>
    ∃ z ∈ poly (fun r c => aeval (t k) (a r c)) (fun r => aeval (t k) (b r)),
      (∀ r ∈ B, ∑ c, aeval (t k) (a r c) * z c = aeval (t k) (b r)) ∧
      ∀ v : ι → ℝ, (∀ r ∈ B, ∑ c, aeval (t k) (a r c) * v c = 0) → v = 0
  have hfB : ∃ᶠ k in atTop, ∃ B, Good k B := by
    refine hfreq.mono fun k hk => ?_
    obtain ⟨z, hz, hker⟩ := rat_vertex _ _ hk M (hbdd k)
    exact ⟨Finset.univ.filter fun r => ∑ c, aeval (t k) (a r c) * z c = aeval (t k) (b r),
      z, hz, fun r hr => (Finset.mem_filter.1 hr).2,
      fun v hv => hker v fun r hr => hv r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)⟩
  obtain ⟨B, hB⟩ : ∃ B, ∃ᶠ k in atTop, Good k B := by
    by_contra h
    push_neg at h
    exact hfB ((eventually_all.2 h).mono fun k hk ⟨B, hB⟩ => hk B hB)
  obtain ⟨φ, hφ, hφG⟩ := extraction_of_frequently_atTop hB
  choose zs hzP hzact hzker using hφG
  let Gp : Matrix ι ι ℚ[X] := fun c d => ∑ r ∈ B, a r c * a r d
  let hp : ι → ℚ[X] := fun c => ∑ r ∈ B, a r c * b r
  have key : ∀ k, aeval (t (φ k)) Gp.det ≠ 0 ∧
      ∀ c, zs k c = aeval (t (φ k)) (Gp.updateCol c hp).det / aeval (t (φ k)) Gp.det := by
    intro k
    obtain ⟨h1, h2⟩ := rat_gram B _ _ (zs k) (hzact k) (hzker k)
    have eG : (fun c d => ∑ r ∈ B, aeval (t (φ k)) (a r c) * aeval (t (φ k)) (a r d) :
        Matrix ι ι ℝ) = Gp.map (aeval (t (φ k))) := by
      ext c d
      show _ = aeval (t (φ k)) (∑ r ∈ B, a r c * a r d)
      simp only [map_sum, map_mul]
    have eh : (fun c => ∑ r ∈ B, aeval (t (φ k)) (a r c) * aeval (t (φ k)) (b r)) =
        (aeval (t (φ k))) ∘ hp := by
      funext c; simp [hp, map_sum, map_mul]
    have dG : aeval (t (φ k)) Gp.det = (Gp.map (aeval (t (φ k)))).det :=
      RingHom.map_det ((aeval (t (φ k)) : ℚ[X] →ₐ[ℚ] ℝ) : ℚ[X] →+* ℝ) Gp
    have dN : ∀ c, aeval (t (φ k)) (Gp.updateCol c hp).det =
        ((Gp.map (aeval (t (φ k)))).updateCol c ((aeval (t (φ k))) ∘ hp)).det := by
      intro c
      rw [← Matrix.map_updateCol]
      exact RingHom.map_det ((aeval (t (φ k)) : ℚ[X] →ₐ[ℚ] ℝ) : ℚ[X] →+* ℝ) _
    simp only [eG, eh] at h1 h2
    refine ⟨dG ▸ h1, fun c => ?_⟩
    rw [dG, dN c, ← h2 c]
    field_simp
  have hQ : Gp.det ≠ 0 := fun h => (key 0).1 (by simp [h])
  have hlim : ∀ c, ∃ r : ℚ, Tendsto (fun k => zs k c) atTop (𝓝 (r : ℝ)) := by
    intro c
    obtain ⟨r, hr⟩ := rat_ratfun_limit ((Gp.updateCol c hp).det) Gp.det hQ (t ∘ φ)
      (ht.comp hφ.tendsto_atTop) (fun k => htne _) M
      (fun k => by rw [Function.comp_apply, ← (key k).2 c]; exact hbdd _ _ (hzP k) c)
    exact ⟨r, hr.congr fun k => ((key k).2 c).symm⟩
  choose q hq using hlim
  exact ⟨q, φ, zs, hφ, hzP, tendsto_pi_nhds.2 hq⟩
end ProperEqExtensive.T57.RatH
open Filter Topology
noncomputable section
namespace ProperEqExtensive.T57.RatH
open ProperEqExtensive Classical
theorem rb_pure_data (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) :
    s ∈ T.seqPoly ∧ ∀ i, s i = 0 ∨ s i = 1 := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨(Finset.mem_filter.mp hb).2, fun i => by simp [TFDP.toReal]⟩
theorem rb_lp_anc_depth (T : TFDP) {a b : Fin T.m} (h : T.Anc a b) :
    T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨j, hd, rfl⟩ := h
    exact ih.trans (T.depth_lt _ j hd).le
theorem rb_lp_anc_step (T : TFDP) {a b : Fin T.m} {j : Fin T.k}
    (hd : T.dec b = some j) (h : T.Anc a b) : a = b ∨ T.Anc a (T.parent j) := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨c, hc, k, hk, rfl⟩
  · exact .inl he.symm
  · obtain rfl := Option.some.inj (hd.symm.trans hk)
    exact .inr hc
theorem rb_lp_choose (T : TFDP) (P : Fin T.m → Prop)
    (hup : ∀ b j, T.dec b = some j → P b → P (T.parent j))
    (hdown : ∀ j, P (T.parent j) → ∃ b, T.dec b = some j ∧ P b)
    (i : Fin T.m) (hi : P i) (j : Fin T.k) :
    ∃ a, T.dec a = some j ∧ (P (T.parent j) → P a) ∧
      ∀ b, T.Anc b i → T.dec b = some j → b = a := by
  induction i using (measure T.depth).wf.induction
  rename_i i ih
  cases hd : T.dec i with
  | none =>
    have h : ∃ a, T.dec a = some j ∧ (P (T.parent j) → P a) := by
      by_cases hp : P (T.parent j)
      · obtain ⟨a, ha, hpa⟩ := hdown j hp
        exact ⟨a, ha, fun _ => hpa⟩
      · obtain ⟨a, ha⟩ := T.actions_nonempty j
        exact ⟨a, ha, fun h => (hp h).elim⟩
    obtain ⟨a, ha, hpa⟩ := h
    refine ⟨a, ha, hpa, fun b hb hj => ?_⟩
    rcases Relation.ReflTransGen.cases_tail hb with he | ⟨_, _, k, hk, _⟩
    · rw [← he, hd] at hj
      contradiction
    · rw [hd] at hk
      contradiction
  | some k =>
    by_cases he : k = j
    · subst k
      refine ⟨i, hd, fun _ => hi, fun b hb hj => ?_⟩
      rcases rb_lp_anc_step T hd hb with h | h
      · exact h
      · exact ((T.depth_lt b j hj).not_ge (rb_lp_anc_depth T h)).elim
    obtain ⟨a, ha, hpa, hs⟩ := ih (T.parent k) (T.depth_lt i k hd) (hup i k hd hi)
    refine ⟨a, ha, hpa, fun b hb hj => ?_⟩
    rcases rb_lp_anc_step T hd hb with rfl | h
    · exact (he (Option.some.inj (hd.symm.trans hj))).elim
    · exact hs b h hj
theorem rb_lp_reach (T : TFDP) (P : Fin T.m → Prop) (hr : P T.root)
    (hup : ∀ b j, T.dec b = some j → P b → P (T.parent j))
    (hdown : ∀ j, P (T.parent j) → ∃ b, T.dec b = some j ∧ P b)
    (i : Fin T.m) (hi : P i) :
    ∃ s ∈ T.pure, s i = 1 ∧ ∀ b, s b = 1 → P b := by
  choose a ha using rb_lp_choose T P hup hdown i hi
  let C (b : Fin T.m) := ∀ c, T.Anc c b → ∀ j, T.dec c = some j → c = a j
  have hroot : C T.root := by
    intro c hc j hd
    have hn := (T.dec_eq_none_iff T.root).2 rfl
    rcases Relation.ReflTransGen.cases_tail hc with he | ⟨_, _, k, hk, _⟩
    · rw [← he, hn] at hd
      contradiction
    · rw [hn] at hk
      contradiction
  have hstep (b : Fin T.m) (j : Fin T.k) (hd : T.dec b = some j) :
      C b ↔ C (T.parent j) ∧ b = a j := by
    constructor
    · intro h
      exact ⟨fun c hc => h c (Relation.ReflTransGen.tail hc ⟨j, hd, rfl⟩),
        h b Relation.ReflTransGen.refl j hd⟩
    · rintro ⟨h, he⟩ c hc k hk
      rcases rb_lp_anc_step T hd hc with rfl | h'
      · obtain rfl := Option.some.inj (hd.symm.trans hk)
        exact he
      · exact h c h' k hk
  let s := T.toReal (fun b => decide (C b))
  have hs (b) : s b = if C b then 1 else 0 := by simp [s, TFDP.toReal]
  have hs1 (b) : s b = 1 ↔ C b := by simp [hs]
  have hf : s ∈ T.seqPoly := by
    refine ⟨(hs1 _).2 hroot, fun j => ?_, fun b => ?_⟩
    · have hj : a j ∈ T.acts j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha j).1⟩
      rw [Finset.sum_eq_single_of_mem _ hj]
      · simp [hs, hstep _ _ (ha j).1]
      · intro b hb hne
        have hd := (Finset.mem_filter.mp hb).2
        exact (hs b).trans (if_neg fun h => hne ((hstep b j hd).mp h).2)
    · rw [hs]
      split <;> norm_num
  refine ⟨s, Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩,
    (hs1 _).2 (fun c hc j => (ha j).2.2 c hc), ?_⟩
  intro b
  rw [hs1]
  induction b using (measure T.depth).wf.induction
  rename_i b ih
  intro h
  cases hd : T.dec b with
  | none => rwa [(T.dec_eq_none_iff b).1 hd]
  | some j =>
    obtain ⟨hp, he⟩ := (hstep b j hd).mp h
    rw [he]
    exact (ha j).2.1 (ih _ (T.depth_lt b j hd) hp)
theorem rb_lp_flow_bound (T : TFDP) (u : Fin T.m → ℝ) (i : Fin T.m) (M : ℝ)
    (hM : ∀ s ∈ T.pure, s i = 1 → ip u s ≤ M) (x : Fin T.m → ℝ)
    (hx : ∀ b, 0 ≤ x b) (hf : ∀ j, x (T.parent j) = ∑ b ∈ T.acts j, x b)
    (hi : x i = x T.root) : ip u x ≤ x i * M := by
  let supp (z : Fin T.m → ℝ) := Finset.univ.filter fun b => 0 < z b
  induction x using (measure fun z => (supp z).card).wf.induction
  rename_i x ih
  have hle (b j) (hd : T.dec b = some j) : x b ≤ x (T.parent j) := by
    rw [hf]
    exact Finset.single_le_sum (fun c _ => hx c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  by_cases hr : 0 < x T.root
  · have hdown (j) (hp : 0 < x (T.parent j)) : ∃ b, T.dec b = some j ∧ 0 < x b := by
      by_contra! h
      rw [hf] at hp
      exact hp.not_ge (Finset.sum_nonpos fun b hb => h b (Finset.mem_filter.mp hb).2)
    obtain ⟨s, hs, hsi, hsub⟩ := rb_lp_reach T (fun b => 0 < x b) hr
      (fun b j hd h => h.trans_le (hle b j hd)) hdown i (hi.symm ▸ hr)
    obtain ⟨⟨hsr, hsf, hsn⟩, hs01⟩ := rb_pure_data T s hs
    obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun b => s b = 1).exists_min_image x
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩⟩
    have hsk := (Finset.mem_filter.mp hk).2
    have hpos := hsub k hsk
    let y (b) := x b - x k * s b
    have hy (b) : 0 ≤ y b := by
      apply sub_nonneg.mpr
      rcases hs01 b with hb | hb
      · simpa [hb] using hx b
      · rw [hb, mul_one]
        exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    have hyf (j) : y (T.parent j) = ∑ b ∈ T.acts j, y b := by
      simp only [y, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hf j, ← hsf j]
    have hyi : y i = y T.root := by simp [y, hsi, hsr, hi]
    have hlt : (supp y).card < (supp x).card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨k, ?_, ?_⟩
      · intro b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans_le
          (sub_le_self _ (mul_nonneg hpos.le (hsn b)))⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      · simp [supp, y, hsk]
    have hrec := ih y hlt hy hyf hyi
    have hip : ip u y = ip u x - x k * ip u s := by
      unfold ip
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by dsimp [y]; ring
    rw [hip, show y i = x i - x k by simp [y, hsi]] at hrec
    linarith only [hrec, mul_le_mul_of_nonneg_left (hM s hs hsi) hpos.le]
  · have hz (b) : x b = 0 := by
      apply le_antisymm _ (hx b)
      induction b using (measure T.depth).wf.induction
      rename_i b ihb
      cases hd : T.dec b with
      | none => rw [(T.dec_eq_none_iff b).1 hd]; exact le_of_not_gt hr
      | some j => exact (hle b j hd).trans (ihb _ (T.depth_lt b j hd))
    simp [ip, hz]
theorem rb_best_data (T : TFDP) (u : Fin T.m → ℝ) (i : Fin T.m) :
    (∃ s ∈ T.pure, s i = 1 ∧ ip u s = T.ustar u i) ∧
    ∀ s ∈ T.pure, s i = 1 → ip u s ≤ T.ustar u i := by
  obtain ⟨t, ht, hti, _⟩ := rb_lp_reach T (fun _ => True) trivial (fun _ _ _ _ => trivial)
    (fun j _ => (T.actions_nonempty j).imp fun _ h => ⟨h, trivial⟩) i trivial
  obtain ⟨s, hs, hmax⟩ := (T.pureThrough i).exists_max_image (ip u)
    ⟨t, Finset.mem_filter.mpr ⟨ht, hti⟩⟩
  obtain ⟨hsp, hsi⟩ := Finset.mem_filter.mp hs
  have hM : ∀ t ∈ T.pure, t i = 1 → ip u t ≤ ip u s := fun t ht hti =>
    hmax t (Finset.mem_filter.mpr ⟨ht, hti⟩)
  have he : T.ustar u i = ip u s := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨s, ⟨(rb_pure_data T s hsp).1, hsi⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, ⟨⟨hr, hf, hx⟩, hi⟩, rfl⟩
    simpa only [hi, one_mul] using rb_lp_flow_bound T u i (ip u s) hM x hx hf (hi.trans hr.symm)
  rw [he]
  exact ⟨⟨s, hsp, hsi, rfl⟩, hM⟩
theorem rb_bridge_group {α κ : Type} [Fintype κ] [DecidableEq κ]
    (l : List α) (k : α → κ) (c : α → ℝ) (v : κ → ℝ) :
    ip (fun σ => ((l.filter (fun t => k t = σ)).map c).sum) v =
      (l.map fun t => c t * v (k t)).sum := by
  unfold ip
  induction l with
  | nil => simp
  | cons t l ih =>
    have step (σ : κ) :
        (((t :: l).filter (fun z => k z = σ)).map c).sum =
          (if k t = σ then c t else 0) + ((l.filter (fun z => k z = σ)).map c).sum := by
      by_cases h : k t = σ <;> simp [h]
    simp only [step, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp [ite_mul]
theorem rx_seqPoly_le_one (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) :
    ∀ σ, x σ ≤ 1 := by
  obtain ⟨hroot, hpar, hnn⟩ := hx
  have key : ∀ n, ∀ σ, T.depth σ = n → x σ ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hσ
      cases hd : T.dec σ with
      | none => rw [(T.dec_eq_none_iff σ).1 hd, hroot]
      | some j =>
        have h1 : x σ ≤ x (T.parent j) := by
          rw [hpar j]
          apply Finset.single_le_sum (fun τ _ => hnn τ)
          simp [TFDP.acts, hd]
        exact h1.trans (ih _ (hσ ▸ T.depth_lt σ j hd) _ rfl)
  exact fun σ => key _ σ rfl
theorem rx_seqPoly_closed (T : TFDP) : IsClosed T.seqPoly := by
  unfold TFDP.seqPoly
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const) (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun j => isClosed_eq (continuous_apply _)
      (continuous_finsetSum _ fun τ _ => continuous_apply τ)
  · exact isClosed_iInter fun σ => isClosed_le continuous_const (continuous_apply σ)
theorem rx_seqPoly_convex (T : TFDP) : Convex ℝ T.seqPoly := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simp [hx1, hy1, hab]
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx2 j, hy2 j]
  · intro σ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx3 σ)) (mul_nonneg hb (hy3 σ))
theorem rx_ustar_lip (T : TFDP) (σ : Fin T.m) (u v : Fin T.m → ℝ) :
    T.ustar u σ ≤ T.ustar v σ + ∑ k, |u k - v k| := by
  unfold TFDP.ustar
  rcases ({x | x ∈ T.seqPoly ∧ x σ = 1} : Set (Fin T.m → ℝ)).eq_empty_or_nonempty with hF | hF
  · rw [hF]; simp only [Set.image_empty, Real.sSup_empty, zero_add]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _
  · have hb : ∀ x ∈ ({x | x ∈ T.seqPoly ∧ x σ = 1} : Set (Fin T.m → ℝ)), ∀ k, |x k| ≤ 1 :=
      fun x hx k => abs_le.mpr ⟨by linarith [hx.1.2.2 k], rx_seqPoly_le_one T x hx.1 k⟩
    apply csSup_le (hF.image _)
    rintro _ ⟨x, hx, rfl⟩
    have hbdd : BddAbove ((fun x => ip v x) '' {x | x ∈ T.seqPoly ∧ x σ = 1}) := by
      refine ⟨∑ k, |v k|, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      unfold ip
      apply Finset.sum_le_sum
      intro k _
      calc v k * y k ≤ |v k * y k| := le_abs_self _
        _ = |v k| * |y k| := abs_mul _ _
        _ ≤ |v k| * 1 := by gcongr; exact hb y hy k
        _ = |v k| := mul_one _
    have hle : ip u x ≤ ip v x + ∑ k, |u k - v k| := by
      unfold ip
      rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro k _
      rw [← sub_mul]
      calc (u k - v k) * x k ≤ |(u k - v k) * x k| := le_abs_self _
        _ = |u k - v k| * |x k| := abs_mul _ _
        _ ≤ |u k - v k| * 1 := by gcongr; exact hb x hx k
        _ = _ := mul_one _
    exact hle.trans (add_le_add_left (le_csSup hbdd ⟨x, hx, rfl⟩) _)
theorem rx_ustar_continuous (T : TFDP) (σ : Fin T.m) : Continuous (fun u => T.ustar u σ) := by
  rw [continuous_iff_continuousAt]; intro u0
  have hg : Tendsto (fun u : Fin T.m → ℝ => ∑ k, |u k - u0 k|) (𝓝 u0) (𝓝 0) := by
    have : Continuous (fun u : Fin T.m → ℝ => ∑ k, |u k - u0 k|) := by fun_prop
    simpa using this.tendsto u0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) hg
  rw [Real.norm_eq_abs, abs_le]
  have e : ∑ k, |u0 k - u k| = ∑ k, |u k - u0 k| :=
    Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
  have h1 := rx_ustar_lip T σ u0 u
  have h2 := rx_ustar_lip T σ u u0
  constructor <;> linarith
theorem rx_uvec_continuous (Γ : EFG) (i : Fin Γ.n) :
    Continuous (fun x : Γ.Profile => Γ.uvec i x) := by
  apply continuous_pi; intro σ
  unfold EFG.uvec
  apply continuous_list_sum
  intro t _
  fun_prop
end ProperEqExtensive.T57.RatH
open Filter Topology
noncomputable section
namespace ProperEqExtensive.T57.RatH
open ProperEqExtensive Classical
theorem rl_decomp (T : TFDP) (x : Fin T.m → ℝ)
    (hx : ∀ b, 0 ≤ x b) (hf : ∀ j, x (T.parent j) = ∑ b ∈ T.acts j, x b) :
    ∃ w : (Fin T.m → ℝ) → ℝ, (∀ s ∈ T.pure, 0 ≤ w s) ∧ ∀ b, x b = ∑ s ∈ T.pure, w s * s b := by
  let supp (z : Fin T.m → ℝ) := Finset.univ.filter fun b => 0 < z b
  induction x using (measure fun z => (supp z).card).wf.induction
  rename_i x ih
  have hle (b j) (hd : T.dec b = some j) : x b ≤ x (T.parent j) := by
    rw [hf]
    exact Finset.single_le_sum (fun c _ => hx c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  by_cases hr : 0 < x T.root
  · have hdown (j) (hp : 0 < x (T.parent j)) : ∃ b, T.dec b = some j ∧ 0 < x b := by
      by_contra! h
      rw [hf] at hp
      exact hp.not_ge (Finset.sum_nonpos fun b hb => h b (Finset.mem_filter.mp hb).2)
    obtain ⟨s, hs, hsi, hsub⟩ := rb_lp_reach T (fun b => 0 < x b) hr
      (fun b j hd h => h.trans_le (hle b j hd)) hdown T.root hr
    obtain ⟨⟨hsr, hsf, hsn⟩, hs01⟩ := rb_pure_data T s hs
    obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun b => s b = 1).exists_min_image x
      ⟨T.root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩⟩
    have hsk := (Finset.mem_filter.mp hk).2
    have hpos := hsub k hsk
    let y (b) := x b - x k * s b
    have hy (b) : 0 ≤ y b := by
      apply sub_nonneg.mpr
      rcases hs01 b with hb | hb
      · simpa [hb] using hx b
      · rw [hb, mul_one]
        exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    have hyf (j) : y (T.parent j) = ∑ b ∈ T.acts j, y b := by
      simp only [y, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hf j, ← hsf j]
    have hlt : (supp y).card < (supp x).card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨k, ?_, ?_⟩
      · intro b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans_le
          (sub_le_self _ (mul_nonneg hpos.le (hsn b)))⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      · simp [supp, y, hsk]
    obtain ⟨w, hw0, hw⟩ := ih y hlt hy hyf
    refine ⟨fun s' => w s' + if s' = s then x k else 0, ?_, ?_⟩
    · intro s' hs'
      have := hw0 s' hs'
      have h2 : (0:ℝ) ≤ if s' = s then x k else 0 := by split_ifs <;> linarith [hpos]
      exact add_nonneg this h2
    · intro b
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', if_pos hs]
      rw [← hw b]
      simp [y]
  · have hz (b) : x b = 0 := by
      apply le_antisymm _ (hx b)
      induction b using (measure T.depth).wf.induction
      rename_i b ihb
      cases hd : T.dec b with
      | none => rw [(T.dec_eq_none_iff b).1 hd]; exact le_of_not_gt hr
      | some j => exact (hle b j hd).trans (ihb _ (T.depth_lt b j hd))
    exact ⟨fun _ => 0, fun _ _ => le_rfl, fun b => by simp [hz]⟩
theorem rl_decomp' (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) :
    ∃ w : (Fin T.m → ℝ) → ℝ, (∀ s ∈ T.pure, 0 ≤ w s) ∧ ∑ s ∈ T.pure, w s = 1 ∧
      ∀ b, x b = ∑ s ∈ T.pure, w s * s b := by
  obtain ⟨w, hw0, hw⟩ := rl_decomp T x hx.2.2 hx.2.1
  refine ⟨w, hw0, ?_, hw⟩
  rw [← hx.1, hw T.root]
  exact Finset.sum_congr rfl fun s hs => by rw [(rb_pure_data T s hs).1.1, mul_one]
theorem rl_ip_uvec (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (s : Fin (Γ.T i).m → ℝ) :
    ip (Γ.uvec i x) s = Γ.U i (Function.update x i s) := by
  unfold EFG.uvec
  rw [rb_bridge_group Γ.terms (fun t => t.seq i)
    (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j)) s]
  unfold EFG.U
  congr 1
  apply List.map_congr_left
  intro t _
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update x i s j (t.seq j))
    (Finset.mem_univ i), Function.update_self]
  have hpe : ∏ j ∈ Finset.univ.erase i, Function.update x i s j (t.seq j) =
      ∏ j ∈ Finset.univ.erase i, x j (t.seq j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hpe]
  ring
abbrev Idx (Γ : EFG) : Type := Σ j : Fin Γ.n, Fin (Γ.T j).m
theorem rl_lin_real (Γ : EFG) (hp : Γ.IsPolymatrix) (i : Fin Γ.n) (s : Fin (Γ.T i).m → ℝ)
    (hs : s ∈ (Γ.T i).seqPoly) :
    ∃ α : Idx Γ → ℝ, ∀ x : Γ.Profile, (∀ j, x j ∈ (Γ.T j).seqPoly) →
      ip (Γ.uvec i x) s = ∑ c, α c * x c.1 c.2 := by
  obtain ⟨A, hA⟩ := hp i
  refine ⟨fun c => if c.1 = i then 0 else ∑ σ, A c.1 σ c.2 * s σ, fun x hx => ?_⟩
  have hux : ∀ j, Function.update x i s j ∈ (Γ.T j).seqPoly := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hs
    · rw [Function.update_of_ne hj]; exact hx j
  let g : Fin Γ.n → ℝ := fun j =>
    ∑ σ, ∑ τ, A j σ τ * Function.update x i s i σ * Function.update x i s j τ
  have e : ∀ j, ∑ τ, (if j = i then (0:ℝ) else ∑ σ, A j σ τ * s σ) * x j τ =
      if j = i then 0 else g j := by
    intro j
    split_ifs with hji
    · simp
    · simp only [g, Function.update_self, Function.update_of_ne hji, Finset.sum_mul]
      rw [Finset.sum_comm]
      try exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by ring
  have e2 : ∑ j, (if j = i then (0:ℝ) else g j) = ∑ j ∈ Finset.univ.erase i, g j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
  rw [rl_ip_uvec, hA _ hux, Fintype.sum_sigma]
  exact (e2.symm.trans (Finset.sum_congr rfl fun j _ => (e j).symm))
theorem rl_uvec_rat (Γ : EFG) (i : Fin Γ.n) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (σ : Fin (Γ.T i).m) :
    ∃ v : ℚ, Γ.uvec i (fun j τ => (xq j τ : ℝ)) σ = v := by
  refine ⟨((Γ.terms.filter fun t => t.seq i = σ).map
    fun t => t.pay i * ∏ j ∈ Finset.univ.erase i, xq j (t.seq j)).sum, ?_⟩
  unfold EFG.uvec
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Rat.cast_prod]
theorem rl_solve {P ι : Type} [Fintype P] [Fintype ι] (M : P → ι → ℚ) (v : P → ℚ) (α : ι → ℝ)
    (h : ∀ p, ∑ c, (M p c : ℝ) * α c = v p) :
    ∃ l : ι → ℚ, ∀ p, ∑ c, M p c * l c = v p := by
  let f : (ι → ℚ) →ₗ[ℚ] (P → ℚ) :=
    { toFun := fun l p => ∑ c, M p c * l c
      map_add' := by intro a b; funext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro r a; funext p; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring }
  by_contra hn
  have hv : v ∉ LinearMap.range f := by
    rintro ⟨l, hl⟩
    exact hn ⟨l, fun p => congrFun hl p⟩
  obtain ⟨φ, hφv, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have hrep : ∀ y : P → ℚ, φ y = ∑ p, y p * φ (Pi.single p 1) := by
    intro y
    conv_lhs => rw [show y = ∑ p, y p • Pi.single p (1 : ℚ) by
      funext q; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum]
  have hcol : ∀ c, ∑ p, M p c * φ (Pi.single p 1) = 0 := by
    intro c
    have hm : φ (f (Pi.single c 1)) ∈ (LinearMap.range f).map φ :=
      ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [hφ, Submodule.mem_bot] at hm
    rw [hrep] at hm
    simpa [f, Pi.single_apply] using hm
  apply hφv
  rw [hrep]
  have : ((∑ p, v p * φ (Pi.single p 1) : ℚ) : ℝ) = 0 := by
    push_cast
    simp only [← h, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have := congrArg (fun q : ℚ => (q : ℝ)) (hcol c)
    push_cast at this
    rw [show ∑ p, (M p c : ℝ) * α c * (φ (Pi.single p 1) : ℝ) =
      α c * ∑ p, (M p c : ℝ) * (φ (Pi.single p 1) : ℝ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring, this, mul_zero]
  exact_mod_cast this
end ProperEqExtensive.T57.RatH
open Filter Topology Polynomial
noncomputable section
namespace ProperEqExtensive.T57.RatH
open ProperEqExtensive Classical
def rx_Phi (Γ : EFG) (ε : ℝ) (x : Γ.Profile) : Set Γ.Profile :=
  {y | ∀ i, (Γ.T i).IsSeqProperBRFloor (Γ.uvec i x) ε (y i)}
theorem rx_graph (Γ : EFG) (ε : ℝ) (xn : ℕ → Γ.Profile) (x : Γ.Profile)
    (hx : Tendsto xn atTop (𝓝 x)) (yn : ℕ → Γ.Profile) (hy : ∀ n, yn n ∈ rx_Phi Γ ε (xn n))
    (y : Γ.Profile) (hyl : Tendsto yn atTop (𝓝 y)) : y ∈ rx_Phi Γ ε x := by
  intro i
  have hyi : ∀ σ, Tendsto (fun n => yn n i σ) atTop (𝓝 (y i σ)) := fun σ =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hyl i) σ
  refine ⟨?_, ?_, ?_⟩
  · exact (rx_seqPoly_closed _).mem_of_tendsto (((continuous_apply i).tendsto y).comp hyl)
      (Eventually.of_forall fun n => (hy n i).1)
  · intro σ
    exact ge_of_tendsto (hyi σ) (Eventually.of_forall fun n => (hy n i).2.1 σ)
  · intro σ σ' hlt
    have hc : Continuous (fun z : Γ.Profile =>
        (Γ.T i).ustar (Γ.uvec i z) σ' - (Γ.T i).ustar (Γ.uvec i z) σ) :=
      ((rx_ustar_continuous _ σ').comp (rx_uvec_continuous Γ i)).sub
        ((rx_ustar_continuous _ σ).comp (rx_uvec_continuous Γ i))
    have hev : ∀ᶠ n in atTop,
        0 < (Γ.T i).ustar (Γ.uvec i (xn n)) σ' - (Γ.T i).ustar (Γ.uvec i (xn n)) σ :=
      ((hc.tendsto x).comp hx).eventually (lt_mem_nhds (sub_pos.2 hlt))
    exact le_of_tendsto_of_tendsto (hyi σ) ((hyi σ').const_mul ε)
      (hev.mono fun n hn => (hy n i).2.2 σ σ' (sub_pos.1 hn))
theorem rx_K_compact (Γ : EFG) : IsCompact {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun σ => isCompact_Icc (a := (0:ℝ)) (b := 1))
  · have : {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} =
        ⋂ i, (fun x : Γ.Profile => x i) ⁻¹' (Γ.T i).seqPoly := by ext; simp
    rw [this]
    exact isClosed_iInter fun i => (rx_seqPoly_closed _).preimage (continuous_apply i)
  · intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i σ
    exact ⟨(hx i).2.2 σ, rx_seqPoly_le_one _ _ (hx i) σ⟩
theorem rx_fixed (Γ : EFG) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 2 / 3) :
    ∃ x : Γ.Profile, Γ.IsEpsSeqProperEqFloor ε x := by
  have hne : ∀ x : Γ.Profile, (rx_Phi Γ ε x).Nonempty := by
    intro x
    choose y hy using fun i => lemma_4_1_exists (Γ.T i) (Γ.uvec i x) ε hε hε1
    exact ⟨y, fun i => ⟨(hy i).1.1, (hy i).2, (hy i).1.2.2⟩⟩
  have hsub : ∀ x, rx_Phi Γ ε x ⊆ {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} :=
    fun x y hy i => (hy i).1
  have hKc := rx_K_compact Γ
  have hKne : ({x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly}).Nonempty := (hne 0).mono (hsub 0)
  have hKconv : Convex ℝ {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} := by
    intro x hx y hy a b ha hb hab i
    exact rx_seqPoly_convex _ (hx i) (hy i) ha hb hab
  have hconv : ∀ x, Convex ℝ (rx_Phi Γ ε x) := by
    intro x y hy z hz a b ha hb hab i
    refine ⟨rx_seqPoly_convex _ (hy i).1 (hz i).1 ha hb hab, fun σ => ?_, fun σ σ' h => ?_⟩
    · have h1 := (hy i).2.1 σ
      have h2 := (hz i).2.1 σ
      show _ ≤ a * y i σ + b * z i σ
      have hc : (ε / 2) ^ (Γ.T i).m = a * (ε / 2) ^ (Γ.T i).m + b * (ε / 2) ^ (Γ.T i).m := by
        rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    · have h1 := (hy i).2.2 σ σ' h
      have h2 := (hz i).2.2 σ σ' h
      show a * y i σ + b * z i σ ≤ ε * (a * y i σ' + b * z i σ')
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hclosed : ∀ x, IsClosed (rx_Phi Γ ε x) := fun x =>
    isSeqClosed_iff_isClosed.mp fun yn y hy hyl =>
      rx_graph Γ ε (fun _ => x) x tendsto_const_nhds yn hy y hyl
  have hat : ∀ x, UpperHemicontinuousAt (rx_Phi Γ ε) x := fun x =>
    UpperHemicontinuousAt.of_sequences hKc.isSeqCompact (Eventually.of_forall hsub)
      (fun xn hx yn hy y hyl => rx_graph Γ ε xn x hx yn hy y hyl)
  have huhc : UpperHemicontinuousOn (rx_Phi Γ ε) {x : Γ.Profile | ∀ i, x i ∈ (Γ.T i).seqPoly} :=
    fun x _ => (hat x).upperHemicontinuousWithinAt _
  obtain ⟨x, hxK, hxx⟩ := FanGlicksberg.kakutani_fan_glicksberg _ hKne hKc hKconv (rx_Phi Γ ε)
    huhc (fun x _ => hsub x) (fun x _ => hne x) (fun x _ => hconv x) (fun x _ => hclosed x)
  exact ⟨x, hxx⟩
theorem rl_agree (Γ : EFG) (D : Idx Γ → ℝ)
    (h : ∀ p : ∀ j, ↥(Γ.T j).pure, ∑ c, D c * (p c.1).val c.2 = 0)
    (x : Γ.Profile) (hx : ∀ j, x j ∈ (Γ.T j).seqPoly) : ∑ c, D c * x c.1 c.2 = 0 := by
  let f : ∀ j, (Fin (Γ.T j).m → ℝ) → ℝ := fun j y => ∑ τ, D ⟨j, τ⟩ * y τ
  have hsum : ∀ y : Γ.Profile, ∑ c, D c * y c.1 c.2 = ∑ j, f j (y j) :=
    fun y => Fintype.sum_sigma _
  have hne : ∀ j, ((Γ.T j).pure).Nonempty := fun j => by
    obtain ⟨s, hs, _⟩ := (rb_best_data (Γ.T j) 0 (Γ.T j).root).1
    exact ⟨s, hs⟩
  let p0 : ∀ j, ↥(Γ.T j).pure := fun j => ⟨(hne j).choose, (hne j).choose_spec⟩
  have hconst : ∀ j, ∀ s ∈ (Γ.T j).pure, f j s = f j (p0 j).val := by
    intro j s hs
    have h1 := h (Function.update p0 j ⟨s, hs⟩)
    have h0 := h p0
    rw [hsum (fun j' => (Function.update p0 j ⟨s, hs⟩ j').val)] at h1
    rw [hsum (fun j' => (p0 j').val)] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1 h0
    rw [Function.update_self] at h1
    have he : ∑ j' ∈ Finset.univ.erase j, f j' (Function.update p0 j ⟨s, hs⟩ j').val =
        ∑ j' ∈ Finset.univ.erase j, f j' (p0 j').val :=
      Finset.sum_congr rfl fun j' hj' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
    rw [he] at h1
    linarith
  rw [hsum x, ← h p0, hsum (fun j => (p0 j).val)]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨w, hw0, hw1, hw⟩ := rl_decomp' _ _ (hx j)
  have e : f j (x j) = ∑ s ∈ (Γ.T j).pure, w s * f j s := by
    simp only [f]
    simp_rw [hw, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun τ _ => by ring
  rw [e, Finset.sum_congr rfl fun s hs => by rw [hconst j s hs], ← Finset.sum_mul, hw1, one_mul]
theorem rl_lin (Γ : EFG) (hp : Γ.IsPolymatrix) (i : Fin Γ.n) (s : Fin (Γ.T i).m → ℝ)
    (hs : s ∈ (Γ.T i).pure) :
    ∃ l : Idx Γ → ℚ, ∀ x : Γ.Profile, (∀ j, x j ∈ (Γ.T j).seqPoly) →
      ip (Γ.uvec i x) s = ∑ c, (l c : ℝ) * x c.1 c.2 := by
  obtain ⟨α, hα⟩ := rl_lin_real Γ hp i s (rb_pure_data _ s hs).1
  let rq : (∀ j, ↥(Γ.T j).pure) → ∀ j, Fin (Γ.T j).m → ℚ :=
    fun p j τ => if (p j).val τ = 1 then 1 else 0
  have hrq : ∀ (p : ∀ j, ↥(Γ.T j).pure) j τ, ((rq p j τ : ℚ) : ℝ) = (p j).val τ := by
    intro p j τ
    rcases (rb_pure_data _ _ (p j).2).2 τ with h | h <;> simp [rq, h]
  let sq : Fin (Γ.T i).m → ℚ := fun τ => if s τ = 1 then 1 else 0
  have hsq : ∀ τ, ((sq τ : ℚ) : ℝ) = s τ := by
    intro τ
    rcases (rb_pure_data _ _ hs).2 τ with h | h <;> simp [sq, h]
  have hval : ∀ p : ∀ j, ↥(Γ.T j).pure, ∃ v : ℚ, ip (Γ.uvec i (fun j => (p j).val)) s = v := by
    intro p
    have e : (fun j => (p j).val) = (fun j τ => ((rq p j τ : ℚ) : ℝ)) := by
      funext j τ; rw [hrq]
    choose u hu using rl_uvec_rat Γ i (rq p)
    refine ⟨∑ σ, u σ * sq σ, ?_⟩
    rw [e]
    unfold ip
    push_cast
    exact Finset.sum_congr rfl fun σ _ => by rw [hu σ, hsq σ]
  choose v hv using hval
  have hpp : ∀ (p : ∀ j, ↥(Γ.T j).pure) j, (p j).val ∈ (Γ.T j).seqPoly :=
    fun p j => (rb_pure_data _ _ (p j).2).1
  obtain ⟨l, hl⟩ := rl_solve (fun (p : ∀ j, ↥(Γ.T j).pure) (c : Idx Γ) => rq p c.1 c.2) v α
    (fun p => by
      rw [← hv p, hα _ (hpp p)]
      exact Finset.sum_congr rfl fun c _ => by rw [hrq]; ring)
  refine ⟨l, fun x hx => ?_⟩
  rw [hα x hx]
  have key := rl_agree Γ (fun c => (l c : ℝ) - α c) (fun p => by
    have h1 := congrArg (fun q : ℚ => (q : ℝ)) (hl p)
    push_cast at h1
    have h2 := hα _ (hpp p)
    rw [hv p] at h2
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h3 : ∑ c, (l c : ℝ) * (p c.1).val c.2 = (v p : ℝ) := by
      rw [← h1]; exact Finset.sum_congr rfl fun c _ => by rw [hrq]; ring
    rw [h3, ← h2]; ring) x hx
  simp only [sub_mul, Finset.sum_sub_distrib] at key
  linarith
def lamQ (Γ : EFG) (hp : Γ.IsPolymatrix) (i : Fin Γ.n) (s : Fin (Γ.T i).m → ℝ) : Idx Γ → ℚ :=
  if hs : s ∈ (Γ.T i).pure then (rl_lin Γ hp i s hs).choose else 0
theorem lamQ_spec (Γ : EFG) (hp : Γ.IsPolymatrix) (i : Fin Γ.n) (s : Fin (Γ.T i).m → ℝ)
    (hs : s ∈ (Γ.T i).pure) (x : Γ.Profile) (hx : ∀ j, x j ∈ (Γ.T j).seqPoly) :
    ip (Γ.uvec i x) s = ∑ c, (lamQ Γ hp i s c : ℝ) * x c.1 c.2 := by
  unfold lamQ
  rw [dif_pos hs]
  exact (rl_lin Γ hp i s hs).choose_spec x hx
abbrev Dat (Γ : EFG) : Type :=
  (∀ i (σ : Fin (Γ.T i).m), ↥((Γ.T i).pureThrough σ)) ×
    (∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → Ordering)
abbrev Row (Γ : EFG) : Type :=
  (Fin Γ.n × Bool) ⊕ ((Σ i, Fin (Γ.T i).k) × Bool) ⊕ Idx Γ ⊕
    (Σ i, Fin (Γ.T i).m × ↥((Γ.T i).pure)) ⊕ ((Σ i, Fin (Γ.T i).m × Fin (Γ.T i).m) × Bool) ⊕
      (Σ i, Fin (Γ.T i).m × Fin (Γ.T i).m)
def ind {Γ : EFG} (c c' : Idx Γ) : ℚ := if c = c' then 1 else 0
def sgn (b : Bool) : ℚ := if b then 1 else -1
def rowA (Γ : EFG) (hp : Γ.IsPolymatrix) (D : Dat Γ) : Row Γ → Idx Γ → ℚ[X]
  | Sum.inl (i, b) => fun c => C (sgn b * ind c ⟨i, (Γ.T i).root⟩)
  | Sum.inr (Sum.inl (⟨i, j⟩, b)) => fun c =>
      C (sgn b * (ind c ⟨i, (Γ.T i).parent j⟩ - ∑ σ ∈ (Γ.T i).acts j, ind c ⟨i, σ⟩))
  | Sum.inr (Sum.inr (Sum.inl c')) => fun c => C (- ind c c')
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, σ, s⟩))) => fun c =>
      if s.val σ = 1 then C (lamQ Γ hp i s.val c - lamQ Γ hp i (D.1 i σ).val c) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨i, σ, σ'⟩, b))))) => fun c =>
      if b then
        (if D.2 i σ σ' = Ordering.gt then 0 else
          C (lamQ Γ hp i (D.1 i σ).val c - lamQ Γ hp i (D.1 i σ').val c))
      else
        (if D.2 i σ σ' = Ordering.lt then 0 else
          C (lamQ Γ hp i (D.1 i σ').val c - lamQ Γ hp i (D.1 i σ).val c))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, σ, σ'⟩)))) => fun c =>
      if D.2 i σ σ' = Ordering.lt then C (ind c ⟨i, σ⟩) - X * C (ind c ⟨i, σ'⟩) else 0
def rowB (Γ : EFG) : Row Γ → ℚ[X]
  | Sum.inl (_, b) => C (sgn b)
  | Sum.inr (Sum.inr (Sum.inl c')) => - (C (1/2) * X) ^ (Γ.T c'.1).m
  | _ => 0
def profOf {Γ : EFG} (z : Idx Γ → ℝ) : Γ.Profile := fun i σ => z ⟨i, σ⟩
theorem ev_C (Γ : EFG) (t : ℝ) (a : Idx Γ → ℚ) (z : Idx Γ → ℝ) :
    ∑ c, aeval t (C (a c)) * z c = ∑ c, (a c : ℝ) * z c := by
  simp [aeval_C]
theorem ev_ind (Γ : EFG) (z : Idx Γ → ℝ) (c' : Idx Γ) :
    ∑ c, ((ind c c' : ℚ) : ℝ) * z c = z c' := by
  simp only [ind, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_one, Rat.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
section sem
variable (Γ : EFG) (hp : Γ.IsPolymatrix) (D : Dat Γ) (ε : ℝ) (z : Idx Γ → ℝ)
def Lz (i : Fin Γ.n) (s : Fin (Γ.T i).m → ℝ) : ℝ := ∑ c, (lamQ Γ hp i s c : ℝ) * z c
theorem sem_root (i : Fin Γ.n) (b : Bool) :
    ∑ c, aeval ε (rowA Γ hp D (Sum.inl (i, b)) c) * z c = (sgn b : ℝ) * z ⟨i, (Γ.T i).root⟩ := by
  show ∑ c, aeval ε (C (sgn b * ind c ⟨i, (Γ.T i).root⟩)) * z c = _
  rw [ev_C]
  push_cast
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ev_ind]
theorem sem_flow (i : Fin Γ.n) (j : Fin (Γ.T i).k) (b : Bool) :
    ∑ c, aeval ε (rowA Γ hp D (Sum.inr (Sum.inl (⟨i, j⟩, b))) c) * z c =
      (sgn b : ℝ) * (z ⟨i, (Γ.T i).parent j⟩ - ∑ σ ∈ (Γ.T i).acts j, z ⟨i, σ⟩) := by
  show ∑ c, aeval ε (C (sgn b * (ind c ⟨i, (Γ.T i).parent j⟩ -
    ∑ σ ∈ (Γ.T i).acts j, ind c ⟨i, σ⟩))) * z c = _
  rw [ev_C]
  push_cast
  simp_rw [mul_assoc, sub_mul, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ev_ind, Finset.sum_comm]
  simp_rw [ev_ind]
theorem sem_floor (c' : Idx Γ) :
    ∑ c, aeval ε (rowA Γ hp D (Sum.inr (Sum.inr (Sum.inl c'))) c) * z c = - z c' := by
  show ∑ c, aeval ε (C (- ind c c')) * z c = _
  rw [ev_C]
  push_cast
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib, ev_ind]
theorem semB_root (i : Fin Γ.n) (b : Bool) :
    aeval ε (rowB Γ (Sum.inl (i, b))) = (sgn b : ℝ) := by
  show aeval ε (C (sgn b)) = _
  simp [aeval_C]
theorem semB_floor (c' : Idx Γ) :
    aeval ε (rowB Γ (Sum.inr (Sum.inr (Sum.inl c')))) = - (ε / 2) ^ (Γ.T c'.1).m := by
  show aeval ε (- (C (1/2) * X) ^ (Γ.T c'.1).m) = _
  simp [aeval_C]
  ring
theorem sem_best (i : Fin Γ.n) (σ : Fin (Γ.T i).m) (s : ↥((Γ.T i).pure)) :
    ∑ c, aeval ε (rowA Γ hp D (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, σ, s⟩)))) c) * z c =
      if s.val σ = 1 then Lz Γ hp z i s.val - Lz Γ hp z i (D.1 i σ).val else 0 := by
  show ∑ c, aeval ε (if s.val σ = 1 then
    C (lamQ Γ hp i s.val c - lamQ Γ hp i (D.1 i σ).val c) else 0) * z c = _
  split_ifs
  · rw [ev_C]; push_cast; simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]; rfl
  · simp
theorem sem_ordT (i : Fin Γ.n) (σ σ' : Fin (Γ.T i).m) :
    ∑ c, aeval ε (rowA Γ hp D (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨i, σ, σ'⟩, true)))))) c)
      * z c = if D.2 i σ σ' = Ordering.gt then 0 else
        Lz Γ hp z i (D.1 i σ).val - Lz Γ hp z i (D.1 i σ').val := by
  show ∑ c, aeval ε (if D.2 i σ σ' = Ordering.gt then 0 else
          C (lamQ Γ hp i (D.1 i σ).val c - lamQ Γ hp i (D.1 i σ').val c)) * z c = _
  split_ifs
  · simp
  · rw [ev_C]; push_cast; simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]; rfl
theorem sem_ordF (i : Fin Γ.n) (σ σ' : Fin (Γ.T i).m) :
    ∑ c, aeval ε (rowA Γ hp D (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨i, σ, σ'⟩, false)))))) c)
      * z c = if D.2 i σ σ' = Ordering.lt then 0 else
        Lz Γ hp z i (D.1 i σ').val - Lz Γ hp z i (D.1 i σ).val := by
  show ∑ c, aeval ε (if D.2 i σ σ' = Ordering.lt then 0 else
          C (lamQ Γ hp i (D.1 i σ').val c - lamQ Γ hp i (D.1 i σ).val c)) * z c = _
  split_ifs
  · simp
  · rw [ev_C]; push_cast; simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]; rfl
theorem sem_eps (i : Fin Γ.n) (σ σ' : Fin (Γ.T i).m) :
    ∑ c, aeval ε (rowA Γ hp D (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, σ, σ'⟩))))) c)
      * z c = if D.2 i σ σ' = Ordering.lt then z ⟨i, σ⟩ - ε * z ⟨i, σ'⟩ else 0 := by
  show ∑ c, aeval ε (if D.2 i σ σ' = Ordering.lt then
    C (ind c ⟨i, σ⟩) - X * C (ind c ⟨i, σ'⟩) else 0) * z c = _
  split_ifs
  · simp only [map_sub, map_mul, aeval_X, aeval_C, eq_ratCast, sub_mul, Finset.sum_sub_distrib]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ev_ind, ev_ind]
  · simp
theorem semB_zero_best (i : Fin Γ.n) (σ : Fin (Γ.T i).m) (s : ↥((Γ.T i).pure)) :
    aeval ε (rowB Γ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, σ, s⟩))))) = 0 := by
  show aeval ε (0 : ℚ[X]) = 0; simp
end sem
theorem semB_flow (Γ : EFG) (ε : ℝ) (i : Fin Γ.n) (j : Fin (Γ.T i).k) (b : Bool) :
    aeval ε (rowB Γ (Sum.inr (Sum.inl (⟨i, j⟩, b)))) = 0 := by
  show aeval ε (0 : ℚ[X]) = 0; simp
theorem semB_ord (Γ : EFG) (ε : ℝ) (i : Fin Γ.n) (σ σ' : Fin (Γ.T i).m) (b : Bool) :
    aeval ε (rowB Γ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨i, σ, σ'⟩, b))))))) = 0 := by
  show aeval ε (0 : ℚ[X]) = 0; simp
theorem semB_eps (Γ : EFG) (ε : ℝ) (i : Fin Γ.n) (σ σ' : Fin (Γ.T i).m) :
    aeval ε (rowB Γ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, σ, σ'⟩)))))) = 0 := by
  show aeval ε (0 : ℚ[X]) = 0; simp
theorem rm_P1 (Γ : EFG) (hp : Γ.IsPolymatrix) (D : Dat Γ) (ε : ℝ) (hε : 0 < ε) (z : Idx Γ → ℝ)
    (hz : z ∈ poly (fun r c => aeval ε (rowA Γ hp D r c)) (fun r => aeval ε (rowB Γ r))) :
    Γ.IsEpsSeqProperEqFloor ε (profOf z) := by
  replace hz : ∀ r, ∑ c, aeval ε (rowA Γ hp D r c) * z c ≤ aeval ε (rowB Γ r) := hz
  have hroot : ∀ i, z ⟨i, (Γ.T i).root⟩ = 1 := by
    intro i
    have h1 := hz (Sum.inl (i, true))
    have h2 := hz (Sum.inl (i, false))
    rw [sem_root, semB_root] at h1 h2
    simp [sgn] at h1 h2
    linarith
  have hflow : ∀ i j, z ⟨i, (Γ.T i).parent j⟩ = ∑ σ ∈ (Γ.T i).acts j, z ⟨i, σ⟩ := by
    intro i j
    have h1 := hz (Sum.inr (Sum.inl (⟨i, j⟩, true)))
    have h2 := hz (Sum.inr (Sum.inl (⟨i, j⟩, false)))
    rw [sem_flow, semB_flow] at h1 h2
    simp [sgn] at h1 h2
    linarith
  have hfloor : ∀ c : Idx Γ, (ε / 2) ^ (Γ.T c.1).m ≤ z c := by
    intro c
    have h := hz (Sum.inr (Sum.inr (Sum.inl c)))
    rw [sem_floor, semB_floor] at h
    linarith
  have hseq : ∀ i, profOf z i ∈ (Γ.T i).seqPoly := fun i =>
    ⟨hroot i, hflow i, fun σ => le_trans (by positivity) (hfloor ⟨i, σ⟩)⟩
  have hL : ∀ i s, s ∈ (Γ.T i).pure → ip (Γ.uvec i (profOf z)) s = Lz Γ hp z i s :=
    fun i s hs => lamQ_spec Γ hp i s hs (profOf z) hseq
  have hbest : ∀ i σ, (Γ.T i).ustar (Γ.uvec i (profOf z)) σ = Lz Γ hp z i (D.1 i σ).val := by
    intro i σ
    obtain ⟨⟨s, hs, hsσ, hse⟩, hmax⟩ := rb_best_data (Γ.T i) (Γ.uvec i (profOf z)) σ
    have hsel := Finset.mem_filter.1 (D.1 i σ).2
    have h := hz (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, σ, ⟨s, hs⟩⟩))))
    rw [sem_best, semB_zero_best, if_pos hsσ] at h
    rw [← hL i _ hsel.1]
    apply le_antisymm
    · change Lz Γ hp z i s - _ ≤ 0 at h
      rw [← hse, hL i s hs, hL i _ hsel.1]; linarith
    · exact hmax _ hsel.1 hsel.2
  intro i
  refine ⟨hseq i, fun σ => hfloor ⟨i, σ⟩, fun σ σ' hlt => ?_⟩
  rw [hbest, hbest] at hlt
  by_cases ho : D.2 i σ σ' = Ordering.lt
  · have h := hz (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, σ, σ'⟩)))))
    rw [sem_eps, if_pos ho, semB_eps] at h
    show z ⟨i, σ⟩ ≤ ε * z ⟨i, σ'⟩
    linarith
  · have h := hz (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨i, σ, σ'⟩, false))))))
    rw [sem_ordF, if_neg ho, semB_ord] at h
    linarith
theorem rm_P2 (Γ : EFG) (hp : Γ.IsPolymatrix) (ε : ℝ) (x : Γ.Profile)
    (hx : Γ.IsEpsSeqProperEqFloor ε x) :
    ∃ D : Dat Γ, (fun c : Idx Γ => x c.1 c.2) ∈
      poly (fun r c => aeval ε (rowA Γ hp D r c)) (fun r => aeval ε (rowB Γ r)) := by
  set z : Idx Γ → ℝ := fun c => x c.1 c.2 with hzdef
  have hseq : ∀ i, x i ∈ (Γ.T i).seqPoly := fun i => (hx i).1
  have hL : ∀ i s, s ∈ (Γ.T i).pure → ip (Γ.uvec i x) s = Lz Γ hp z i s :=
    fun i s hs => lamQ_spec Γ hp i s hs x hseq
  have hsel : ∀ i σ, ∃ s ∈ (Γ.T i).pureThrough σ,
      ip (Γ.uvec i x) s = (Γ.T i).ustar (Γ.uvec i x) σ := by
    intro i σ
    obtain ⟨⟨s, hs, hsσ, he⟩, _⟩ := rb_best_data (Γ.T i) (Γ.uvec i x) σ
    exact ⟨s, Finset.mem_filter.2 ⟨hs, hsσ⟩, he⟩
  choose sel hselm hsele using hsel
  let D : Dat Γ := (fun i σ => ⟨sel i σ, hselm i σ⟩,
    fun i σ σ' => compare ((Γ.T i).ustar (Γ.uvec i x) σ) ((Γ.T i).ustar (Γ.uvec i x) σ'))
  have hLsel : ∀ i σ, Lz Γ hp z i (D.1 i σ).val = (Γ.T i).ustar (Γ.uvec i x) σ := fun i σ => by
    rw [← hL i _ (Finset.mem_filter.1 (hselm i σ)).1]; exact hsele i σ
  refine ⟨D, ?_⟩
  suffices H : ∀ r, ∑ c, aeval ε (rowA Γ hp D r c) * z c ≤ aeval ε (rowB Γ r) from H
  intro r
  rcases r with ⟨i, b⟩ | ⟨⟨i, j⟩, b⟩ | c' | ⟨i, σ, s⟩ | ⟨⟨i, σ, σ'⟩, b⟩ | ⟨i, σ, σ'⟩
  · rw [sem_root, semB_root]
    rw [show z ⟨i, (Γ.T i).root⟩ = 1 from (hseq i).1, mul_one]
  · rw [sem_flow, semB_flow]
    rw [show z ⟨i, (Γ.T i).parent j⟩ - ∑ σ ∈ (Γ.T i).acts j, z ⟨i, σ⟩ = 0 from
      sub_eq_zero.2 ((hseq i).2.1 j), mul_zero]
  · rw [sem_floor, semB_floor]
    exact neg_le_neg ((hx c'.1).2.1 c'.2)
  · rw [sem_best, semB_zero_best]
    split_ifs with h
    · have := (rb_best_data (Γ.T i) (Γ.uvec i x) σ).2 s.val s.2 h
      rw [hLsel, ← hL i _ s.2]
      linarith
    · exact le_rfl
  · cases b
    · rw [sem_ordF, semB_ord]
      split_ifs with h
      · exact le_rfl
      · have := (compare_ge_iff_ge).1 h
        rw [hLsel, hLsel]
        linarith
    · rw [sem_ordT, semB_ord]
      split_ifs with h
      · exact le_rfl
      · have := (compare_le_iff_le).1 h
        rw [hLsel, hLsel]
        linarith
  · rw [sem_eps, semB_eps]
    split_ifs with h
    · have := (hx i).2.2 σ σ' (compare_lt_iff_lt.1 h)
      show x i σ - ε * x i σ' ≤ 0
      linarith
    · exact le_rfl
theorem rm_rational (Γ : EFG) (hp : Γ.IsPolymatrix) :
    ∃ q : ∀ i, Fin (Γ.T i).m → ℚ, Γ.IsNFProperEqPoint (Γ.ofRat q) := by
  let et : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hε : ∀ k, 0 < et k ∧ et k ≤ 2 / 3 := by
    intro k
    have : (0:ℝ) ≤ k := k.cast_nonneg
    refine ⟨by positivity, ?_⟩
    show 1 / ((k:ℝ) + 2) ≤ 2 / 3
    rw [div_le_iff₀ (by positivity)]
    linarith
  choose xs hxs using fun k => rx_fixed Γ (et k) (hε k).1 (hε k).2
  choose Dk hDk using fun k => rm_P2 Γ hp (et k) (xs k) (hxs k)
  obtain ⟨D, hD⟩ : ∃ D : Dat Γ, ∃ᶠ k in atTop, Dk k = D := by
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := (eventually_all.2 h).exists
    exact hk (Dk k) rfl
  have hfreq : ∃ᶠ k in atTop, (poly (fun r c => aeval (et k) (rowA Γ hp D r c))
      (fun r => aeval (et k) (rowB Γ r))).Nonempty :=
    hD.mono fun k hk => ⟨_, hk ▸ hDk k⟩
  have ht0 : Tendsto et atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  obtain ⟨q, φ, zs, hφ, hzs, hlim⟩ := rat_param_limit (rowA Γ hp D) (rowB Γ) et ht0
    (fun k => (hε k).1.ne') hfreq 1 (fun k z hz c => by
      have h := rm_P1 Γ hp D (et k) (hε k).1 z hz
      have h1 := (h c.1).1
      have h0 := h1.2.2 c.2
      have hle := rx_seqPoly_le_one _ _ h1 c.2
      change 0 ≤ z c at h0
      change z c ≤ 1 at hle
      rw [abs_le]
      exact ⟨by linarith, hle⟩)
  have hc : Continuous (fun z : Idx Γ → ℝ => (profOf z : Γ.Profile)) :=
    continuous_pi fun i => continuous_pi fun σ => continuous_apply _
  refine ⟨fun i σ => q ⟨i, σ⟩, ((ProperEqExtensive.theorem_4_2).2 Γ _).1
    ⟨fun k => profOf (zs k), fun k => et (φ k), fun k => (hε _).1, ht0.comp hφ.tendsto_atTop,
      (hc.tendsto _).comp hlim, fun k => ?_⟩⟩
  have h := rm_P1 Γ hp D (et (φ k)) (hε _).1 (zs k) (hzs k)
  have hpos := (hε (φ k)).1
  intro i
  exact ⟨(h i).1, fun σ => lt_of_lt_of_le (by positivity) ((h i).2.1 σ), (h i).2.2⟩
end ProperEqExtensive.T57.RatH
open ProperEqExtensive in
theorem solution : (exactPEProblem EFG.IsPolymatrix).Total := by
  intro c
  by_cases h : ∃ Γ : EFG, Γ.IsPolymatrix ∧ c = Γ.enc
  · obtain ⟨Γ, hp, hc⟩ := h
    obtain ⟨q, hq⟩ := ProperEqExtensive.T57.RatH.rm_rational Γ hp
    exact ⟨Γ.encProfile q, Or.inr ⟨Γ, hp, hc, q, rfl, hq⟩⟩
  · exact ⟨[], Or.inl h⟩
