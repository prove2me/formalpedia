-- Prove2me | solution 1 for DuffieHedge.Optimal.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:45:45.243074+00:00
-- url     : https://prove2.me/submissions/7df37372-44c7-4322-b49e-62e48dd3c005

import Mathlib
import Definitions.hex_f3.hex_4b.Def_DuffieHedge_Optimal_Basic
import Theorems.hex_5b.hex_2a.Thm_Peng1990_SMP_ito_add_B
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace DuffieHedge.Optimal.L1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

noncomputable def pm (P : Measure Ω) (t : ℝ≥0) : Measure (ℝ × Ω) :=
  (volume.restrict (Set.Icc (0 : ℝ) t)).prod P

theorem prog_aesm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {F : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (t : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => F q.1.toNNReal q.2) (pm P t) := by
  have h := hF t
  let φ : ℝ × Ω → Set.Iic t × Ω :=
    fun q => (⟨min q.1.toNNReal t, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
  have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 t)) φ := by
    refine @Measurable.prodMk _ _ _ _ Subtype.instMeasurableSpace (𝓕 t) _ _ ?_ ?_
    · exact (measurable_fst.real_toNNReal.min measurable_const).subtype_mk
    · exact Measurable.mono measurable_snd le_rfl (𝓕.le t)
  have hs : StronglyMeasurable (fun q => F (φ q).1 (φ q).2) := h.comp_measurable hφ
  refine hs.aestronglyMeasurable.congr ?_
  have : ∀ᵐ q ∂(pm P t), q.1 ∈ Set.Icc (0 : ℝ) t :=
    (Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [this] with q hq
  have : min q.1.toNNReal t = q.1.toNNReal := by
    apply min_eq_left
    rw [Real.toNNReal_le_iff_le_coe]; exact hq.2
  simp only [φ, this]

theorem lint_sq_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α)
    (f : α → E) : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem prog_N2_eq {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {F : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (t : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t, ‖F s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P =
      eLpNorm (fun q : ℝ × Ω => F q.1.toNNReal q.2) 2 (pm P t) ^ 2 := by
  rw [← lint_sq_eq]
  exact (lintegral_prod_symm (fun q : ℝ × Ω => ‖F q.1.toNNReal q.2‖ₑ ^ 2)
    ((prog_aesm hF t).enorm.pow_const 2)).symm

theorem sq_lt_top_iff (x : ℝ≥0∞) : x ^ 2 < ⊤ ↔ x < ⊤ := by
  constructor
  · intro h; by_contra hc; rw [not_lt, top_le_iff] at hc; simp [hc] at h
  · intro h; exact ENNReal.pow_lt_top h

theorem prog_memLp_iff {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsStronglyProgressive 𝓕 Y) :
    (∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖Y s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P < ⊤) ↔
      MemLp (fun q : ℝ × Ω => Y q.1.toNNReal q.2) 2 (pm P T) := by
  rw [prog_N2_eq hY T, sq_lt_top_iff]
  exact ⟨fun h => ⟨prog_aesm hY T, h⟩, fun h => h.2⟩

theorem enorm_unit (r : ℝ) : ‖(fun _ : Unit => r)‖ₑ = ‖r‖ₑ := by
  rw [enorm_eq_nnnorm, pi_nnnorm_const, ← enorm_eq_nnnorm]

theorem prog_of_unit {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (h : IsStronglyProgressive 𝓕 (fun t ω (_ : Unit) => X t ω)) :
    IsStronglyProgressive 𝓕 X := fun i =>
  (continuous_apply ()).comp_stronglyMeasurable (h i)

theorem prog_to_unit {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (h : IsStronglyProgressive 𝓕 X) :
    IsStronglyProgressive 𝓕 (fun t ω (_ : Unit) => X t ω) := fun i =>
  (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable (h i)

theorem memLp_of_sup {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X)
    (hs : (⨆ t ≤ T, ∫⁻ ω, ‖(fun _ : Unit => X t ω)‖ₑ ^ 2 ∂P) < ⊤) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (X t) 2 P := by
  refine ⟨((hp.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable, ?_⟩
  rw [← sq_lt_top_iff, ← lint_sq_eq]
  refine lt_of_le_of_lt ?_ hs
  simp_rw [enorm_unit]
  exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P) t ht

theorem enorm_sq_le (a b c : ℝ) :
    ‖a + c * b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖c‖ₑ ^ 2 * ‖b‖ₑ ^ 2 := by
  simp only [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (a - c * b)]

variable (M : Market Ω)

theorem F_prog (hM : M.Standing) : IsStronglyProgressive M.filt M.F :=
  prog_of_unit hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem S_prog (hM : M.Standing) : IsStronglyProgressive M.filt M.S :=
  prog_of_unit hM.2.2.2.2.2.2.2.2.2.2.2.2.1.1

theorem S_memLp (hM : M.Standing) : MemLp (M.S M.T) 2 M.P :=
  memLp_of_sup (S_prog M hM) hM.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 le_rfl

theorem gain_memLp {θ G : ℝ≥0 → Ω → ℝ} (h : M.IsGain θ G) {t : ℝ≥0} (ht : t ≤ M.T) :
    MemLp (G t) 2 M.P :=
  memLp_of_sup (prog_of_unit h.1) h.2.1 ht

theorem ts_lincomb (hM : M.Standing) {φ θ : ℝ≥0 → Ω → ℝ} (hφ : M.IsTradingStrategy φ)
    (hθ : M.IsTradingStrategy θ) (c : ℝ) :
    M.IsTradingStrategy (fun s ω => φ s ω + c * θ s ω) := by
  have := hM.1
  have hF := F_prog M hM
  have p1 : IsStronglyProgressive M.filt (fun s ω => φ s ω * M.F s ω) := hφ.1.mul hF
  have p2 : IsStronglyProgressive M.filt (fun s ω => θ s ω * M.F s ω) := hθ.1.mul hF
  have pc : IsStronglyProgressive M.filt (fun s ω => φ s ω + c * θ s ω) :=
    hφ.1.add ((isStronglyProgressive_const M.filt c).mul hθ.1)
  refine ⟨pc, ?_⟩
  have m1 := (prog_memLp_iff p1).1 hφ.2
  have m2 := (prog_memLp_iff p2).1 hθ.2
  have := (prog_memLp_iff (T := M.T) (P := M.P) (pc.mul hF)).2
  refine this ?_
  have h3 := m1.add (m2.const_mul c)
  refine h3.congr_norm ((prog_aesm (pc.mul hF) M.T)) (Eventually.of_forall fun q => ?_)
  simp only [Pi.add_apply]
  congr 1; ring

theorem gain_lincomb (hM : M.Standing) {φ θ Gφ Gθ : ℝ≥0 → Ω → ℝ}
    (hφ : M.IsGain φ Gφ) (hθ : M.IsGain θ Gθ) (c : ℝ) :
    M.IsGain (fun s ω => φ s ω + c * θ s ω) (fun t ω => Gφ t ω + c * Gθ t ω) := by
  have := hM.1
  obtain ⟨p1, s1, J1, hJ1, r1⟩ := hφ
  obtain ⟨p2, s2, J2, hJ2, r2⟩ := hθ
  have q1 := prog_of_unit p1
  have q2 := prog_of_unit p2
  refine ⟨prog_to_unit (q1.add ((isStronglyProgressive_const M.filt c).mul q2)), ?_,
    fun i j => fun t ω => J1 i j t ω + c * J2 i j t ω, ?_, ?_⟩
  · -- sup moment
    simp only [enorm_unit] at s1 s2 ⊢
    have hb : ∀ t ≤ M.T, ∫⁻ ω, ‖Gφ t ω + c * Gθ t ω‖ₑ ^ 2 ∂M.P ≤
        2 * (⨆ t ≤ M.T, ∫⁻ ω, ‖Gφ t ω‖ₑ ^ 2 ∂M.P)
          + 2 * ‖c‖ₑ ^ 2 * (⨆ t ≤ M.T, ∫⁻ ω, ‖Gθ t ω‖ₑ ^ 2 ∂M.P) := by
      intro t ht
      have m1 : Measurable (fun ω => ‖Gφ t ω‖ₑ ^ 2) :=
        (((q1.stronglyAdapted t).mono (M.filt.le t)).measurable.enorm).pow_const 2
      calc ∫⁻ ω, ‖Gφ t ω + c * Gθ t ω‖ₑ ^ 2 ∂M.P
          ≤ ∫⁻ ω, (2 * ‖Gφ t ω‖ₑ ^ 2 + 2 * ‖c‖ₑ ^ 2 * ‖Gθ t ω‖ₑ ^ 2) ∂M.P :=
            lintegral_mono fun ω => enorm_sq_le _ _ _
        _ = 2 * ∫⁻ ω, ‖Gφ t ω‖ₑ ^ 2 ∂M.P + 2 * ‖c‖ₑ ^ 2 * ∫⁻ ω, ‖Gθ t ω‖ₑ ^ 2 ∂M.P := by
            rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1,
              lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top enorm_ne_top))]
        _ ≤ _ := by
            gcongr
            · exact le_iSup₂ (f := fun t (_ : t ≤ M.T) => ∫⁻ ω, ‖Gφ t ω‖ₑ ^ 2 ∂M.P) t ht
            · exact le_iSup₂ (f := fun t (_ : t ≤ M.T) => ∫⁻ ω, ‖Gθ t ω‖ₑ ^ 2 ∂M.P) t ht
    refine lt_of_le_of_lt (iSup₂_le hb) ?_
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) s1,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top (by simp))) s2⟩
  · intro i j
    have h := Peng1990.SMP.ito_add_B M.hBE (hJ1 i j) (Peng1990.SMP.ito_smul (hJ2 i j) c)
    have e : (fun s ω => (φ s ω + c * θ s ω) * M.v s * M.F s ω * M.xiLoad j s) =
        (fun s ω => φ s ω * M.v s * M.F s ω * M.xiLoad j s
          + c * (θ s ω * M.v s * M.F s ω * M.xiLoad j s)) := by
      funext s ω; ring
    have h' : Peng1990.SMP.IsItoIntegral M.filt M.P M.T _ _ _ := h
    convert h' using 1
  · intro t ht
    filter_upwards [r1 t ht, r2 t ht] with ω ⟨i1, e1⟩ ⟨i2, e2⟩
    beta_reduce at i1 i2 e1 e2 ⊢
    set f1 : ℝ → Unit → ℝ := fun s _ => φ s.toNNReal ω * M.m s.toNNReal * M.F s.toNNReal ω
      with hf1
    set f2 : ℝ → Unit → ℝ := fun s _ => θ s.toNNReal ω * M.m s.toNNReal * M.F s.toNNReal ω
      with hf2
    have hfun : (fun s : ℝ => fun _ : Unit =>
        (φ s.toNNReal ω + c * θ s.toNNReal ω) * M.m s.toNNReal * M.F s.toNNReal ω) =
        fun s : ℝ => f1 s + c • f2 s := by
      funext s u; simp only [hf1, hf2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun]
    refine ⟨i1.add (i2.smul c), fun u => ?_⟩
    rw [integral_add (f := f1) (g := fun s => c • f2 s) i1 (i2.smul c), integral_smul]
    have a1 := e1 u
    have a2 := e2 u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at a1 a2 ⊢
    rw [a1, a2]; ring

theorem gain_unique (hM : M.Standing) {θ G G' : ℝ≥0 → Ω → ℝ}
    (h1 : M.IsGain θ G) (h2 : M.IsGain θ G') {t : ℝ≥0} (ht : t ≤ M.T) :
    G t =ᵐ[M.P] G' t := by
  have := hM.1
  obtain ⟨_, _, J1, hJ1, r1⟩ := h1
  obtain ⟨_, _, J2, hJ2, r2⟩ := h2
  have hu : ∀ j, J1 () j t =ᵐ[M.P] J2 () j t := fun j =>
    Peng1990.SMP.ito_unique_ae M.hBE (hJ1 () j) (hJ2 () j) (ae_of_all _ (fun q => rfl)) t ht
  filter_upwards [r1 t ht, r2 t ht, hu 0, hu 1] with ω ⟨_, e1⟩ ⟨_, e2⟩ h0 h1
  have a1 := e1 ()
  have a2 := e2 ()
  simp only [Fin.sum_univ_two] at a1 a2
  rw [a1, a2, h0, h1]

theorem obj_eq {f : Ω → ℝ} {P : Measure Ω} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg _)]
  congr 1; funext ω
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem int_sq_add {P : Measure Ω} {e g : Ω → ℝ} (he : MemLp e 2 P) (hg : MemLp g 2 P)
    (ε : ℝ) : ∫ ω, (e ω + ε * g ω) ^ 2 ∂P =
      ∫ ω, e ω ^ 2 ∂P + 2 * ε * ∫ ω, e ω * g ω ∂P + ε ^ 2 * ∫ ω, g ω ^ 2 ∂P := by
  have i1 := he.integrable_sq
  have i2 : Integrable (fun ω => e ω * g ω) P := he.integrable_mul hg
  have i3 := hg.integrable_sq
  have : (fun ω => (e ω + ε * g ω) ^ 2) =
      fun ω => (e ω ^ 2 + (2 * ε) * (e ω * g ω)) + ε ^ 2 * g ω ^ 2 := by
    funext ω; ring
  rw [this, integral_add (f := fun ω => e ω ^ 2 + 2 * ε * (e ω * g ω))
    (g := fun ω => ε ^ 2 * g ω ^ 2) (i1.add (i2.const_mul _)) (i3.const_mul _),
    integral_add (f := fun ω => e ω ^ 2) (g := fun ω => 2 * ε * (e ω * g ω)) i1 (i2.const_mul _),
    integral_const_mul, integral_const_mul]

end DuffieHedge.Optimal.L1

open DuffieHedge.Optimal DuffieHedge.Optimal.L1

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing) (k L : ℝ)
    (φ Gφ : ℝ≥0 → Ω → ℝ) (hφ : M.IsTradingStrategy φ) (hGφ : M.IsGain φ Gφ) :
    M.SolvesP3 k L φ ↔
      ∀ θ, M.IsTradingStrategy θ → ∀ Gθ, M.IsGain θ Gθ →
        Integrable (fun ω => (L - k * M.S M.T ω - Gφ M.T ω) * Gθ M.T ω) M.P ∧
        ∫ ω, (L - k * M.S M.T ω - Gφ M.T ω) * Gθ M.T ω ∂M.P = 0 := by
  have := hM.1
  have hS := S_memLp M hM
  -- e = W(φ) - L
  have he : MemLp (fun ω => k * M.S M.T ω + Gφ M.T ω - L) 2 M.P :=
    ((hS.const_mul k).add (gain_memLp M hGφ le_rfl)).sub (memLp_const L)
  have hneg : ∀ g : Ω → ℝ, (fun ω => (L - k * M.S M.T ω - Gφ M.T ω) * g ω) =
      fun ω => -((k * M.S M.T ω + Gφ M.T ω - L) * g ω) := by
    intro g; funext ω; ring
  constructor
  · intro hP3 θ hθ Gθ hGθ
    have hg := gain_memLp M hGθ le_rfl
    have hint : Integrable (fun ω => (k * M.S M.T ω + Gφ M.T ω - L) * Gθ M.T ω) M.P :=
      he.integrable_mul hg
    refine ⟨by rw [hneg]; exact hint.neg, ?_⟩
    rw [hneg, integral_neg, neg_eq_zero]
    set A := ∫ ω, (k * M.S M.T ω + Gφ M.T ω - L) * Gθ M.T ω ∂M.P
    set B := ∫ ω, Gθ M.T ω ^ 2 ∂M.P
    set E0 := ∫ ω, (k * M.S M.T ω + Gφ M.T ω - L) ^ 2 ∂M.P
    have hB : 0 ≤ B := integral_nonneg fun ω => sq_nonneg _
    have key : ∀ ε : ℝ, E0 ≤ E0 + 2 * ε * A + ε ^ 2 * B := by
      intro ε
      have h1 := hP3.2 Gφ hGφ _ (ts_lincomb M hM hφ hθ ε) _ (gain_lincomb M hM hGφ hGθ ε)
      unfold Market.objective Market.wealth at h1
      have e2 : (fun ω => k * M.S M.T ω + (Gφ M.T ω + ε * Gθ M.T ω) - L) =
          fun ω => (k * M.S M.T ω + Gφ M.T ω - L) + ε * Gθ M.T ω := by funext ω; ring
      have hm2 : MemLp (fun ω => (k * M.S M.T ω + Gφ M.T ω - L) + ε * Gθ M.T ω) 2 M.P :=
        he.add (hg.const_mul ε)
      beta_reduce at h1
      have o1 := obj_eq he
      have o2 := obj_eq hm2
      have o3 := int_sq_add he hg ε
      beta_reduce at o1 o2 o3
      simp_rw [show ∀ ω, k * M.S M.T ω + (Gφ M.T ω + ε * Gθ M.T ω) - L =
        (k * M.S M.T ω + Gφ M.T ω - L) + ε * Gθ M.T ω from fun ω => by ring] at h1
      rw [o1, o2, o3] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by
        rw [← o3]; exact integral_nonneg fun ω => sq_nonneg _)).1 h1
    have k1 := key (-A / (B + 1))
    have hB1 : 0 < B + 1 := by linarith
    have k2 : (B + 1) ^ 2 * (2 * (-A / (B + 1)) * A + (-A / (B + 1)) ^ 2 * B) =
        -(A ^ 2 * (B + 2)) := by
      field_simp; ring
    have k3 : 0 ≤ 2 * (-A / (B + 1)) * A + (-A / (B + 1)) ^ 2 * B := by linarith
    have k4 : 0 ≤ -(A ^ 2 * (B + 2)) := by rw [← k2]; positivity
    nlinarith [sq_nonneg A]
  · intro horth
    refine ⟨hφ, fun Gφ' hGφ' θ hθ Gθ hGθ => ?_⟩
    have hg := gain_memLp M hGθ le_rfl
    have hu := gain_unique M hM hGφ' hGφ le_rfl
    have hobj : M.objective k L Gφ' = M.objective k L Gφ := by
      unfold Market.objective Market.wealth
      refine lintegral_congr_ae ?_
      filter_upwards [hu] with ω hω
      rw [hω]
    rw [hobj]
    have hd := gain_lincomb M hM hGθ hGφ (-1)
    have hts := ts_lincomb M hM hθ hφ (-1)
    obtain ⟨-, horth0⟩ := horth _ hts _ hd
    beta_reduce at horth0
    rw [hneg, integral_neg, neg_eq_zero] at horth0
    have hdm : MemLp (fun ω => Gθ M.T ω + -1 * Gφ M.T ω) 2 M.P :=
      hg.add ((gain_memLp M hGφ le_rfl).const_mul (-1))
    unfold Market.objective Market.wealth
    have e2 : (fun ω => k * M.S M.T ω + Gθ M.T ω - L) =
        fun ω => (k * M.S M.T ω + Gφ M.T ω - L) + 1 * (Gθ M.T ω + -1 * Gφ M.T ω) := by
      funext ω; ring
    have hm2 : MemLp (fun ω => (k * M.S M.T ω + Gφ M.T ω - L)
        + 1 * (Gθ M.T ω + -1 * Gφ M.T ω)) 2 M.P := he.add (hdm.const_mul 1)
    have o1 := obj_eq he
    have o2 := obj_eq hm2
    have o3 := int_sq_add he hdm 1
    beta_reduce at o1 o2 o3
    beta_reduce
    simp_rw [show ∀ ω, k * M.S M.T ω + Gθ M.T ω - L =
        (k * M.S M.T ω + Gφ M.T ω - L) + 1 * (Gθ M.T ω + -1 * Gφ M.T ω) from fun ω => by ring]
    rw [o1, o2, o3, horth0]
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ ∫ ω, (Gθ M.T ω + -1 * Gφ M.T ω) ^ 2 ∂M.P :=
      integral_nonneg fun ω => sq_nonneg _
    nlinarith
