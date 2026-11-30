-- Prove2me | solution 1 for FourierNeuralOperator.psi_fno_approximates_fno
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T15:32:16.734133+00:00
-- url     : https://prove2.me/submissions/7c910a2e-d4eb-4c5f-9c77-74202f49f9b0

import Mathlib
import Definitions.hex_21.hex_3a.Def_FourierNeuralOperator_Basic

section
open MeasureTheory Set FourierNeuralOperator
open scoped Pointwise

namespace AetherFourier
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable def representative {d : ℕ} (t : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  (2*Real.pi) • ((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val)

theorem representative_coe {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, x i ∈ Ioc (0:ℝ) 1) :
    representative (fun i => (x i : UnitAddCircle)) = (2*Real.pi) • x := by
  unfold representative
  congr 1
  funext i
  change ((AddCircle.equivIoc 1 0 (x i : UnitAddCircle)).val) = x i
  apply AddCircle.equivIoc_coe_of_mem
  simpa using hx i

theorem char_scale {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) = fourierChar k ((2*Real.pi) • x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, div_one,
    fourierChar,pairing,Complex.ofReal_sum,Finset.sum_mul,← Complex.exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat,Complex.ofReal_one,div_one]
  ring

theorem integral_transport {d : ℕ} (F : (Fin d → ℝ) → ℂ) :
    ∫ t : UnitAddTorus (Fin d), F (representative t) =
      ((((2*Real.pi)^d)⁻¹:ℝ):ℂ) * ∫ x in torusBox d, F x := by
  let U : Set (Fin d → ℝ) := Icc 0 1
  let V : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc (0:ℝ) 1}
  have P : 0 < 2*Real.pi := by positivity
  have ea : V =ᵐ[volume] U := by
    have ev : V = Set.univ.pi (fun _ : Fin d => Ioc (0:ℝ) 1) := by ext y; simp [V]
    rw [ev, volume_pi]
    simpa only [U,Pi.zero_apply,Pi.one_apply] using
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
        (f := (0:Fin d → ℝ)) (g := (1:Fin d → ℝ)))
  have he : (2*Real.pi) • U = torusBox d := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ P.ne']
    change ((∀ i, 0 ≤ (2*Real.pi)⁻¹ * x i) ∧ ∀ i, (2*Real.pi)⁻¹*x i ≤ 1) ↔
      ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 2*Real.pi)
    simp only [← div_eq_inv_mul,le_div_iff₀ P,zero_mul,div_le_one P]
  rw [UnitAddTorus.integral_preimage (fun t : UnitAddTorus (Fin d) => F (representative t)) (0 : Fin d → ℝ)]
  simp only [Pi.zero_apply,zero_add]
  change ∫ x in V, F (representative (fun i => (x i:UnitAddCircle))) = _
  calc
    _ = ∫ x in V, F ((2*Real.pi) • x) := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
      intro x hx
      exact congrArg F (representative_coe x hx)
    _ = ∫ x in U, F ((2*Real.pi) • x) := by rw [Measure.restrict_congr_set ea]
    _ = _ := by
      rw [Measure.setIntegral_comp_smul volume F U P.ne',he]
      simp [Module.finrank_pi,abs_of_pos (inv_pos.mpr (pow_pos P _)),Algebra.smul_def]

theorem coeff_transport {d : ℕ} {ι : Type} (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) :
    UnitAddTorus.mFourierCoeff (fun t => (v (representative t) i : ℂ)) k =
       fourierCoeff v k i := by
  unfold UnitAddTorus.mFourierCoeff FourierNeuralOperator.fourierCoeff
  rw [← integral_transport (fun x => (v x i : ℂ)*fourierChar (-k) x)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let x := (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val
  have h : (fun i => (x i : UnitAddCircle)) = t :=
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
  change (UnitAddTorus.mFourier (-k) t) * _ = _ * _
  rw [← h, char_scale]
  rw [h]
  exact mul_comm _ _
end AetherFourier
namespace AetherFourier
open MeasureTheory Set FourierNeuralOperator
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem representative_measurable {d : ℕ} : Measurable (@representative d) := by
  unfold representative
  exact (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).measurable).const_smul (2*Real.pi)

theorem map_representative {d : ℕ} :
    (volume : Measure (UnitAddTorus (Fin d))).map representative =
      ENNReal.ofReal (((2*Real.pi)^d)⁻¹) • torusMeasure d := by
  classical
  have hbox : IsCompact (torusBox d) := isCompact_Icc
  letI : IsFiniteMeasure (torusMeasure d) := ⟨by simpa [torusMeasure] using hbox.measure_lt_top (μ := volume)⟩
  ext s hs
  rw [Measure.map_apply representative_measurable hs,Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  let B := representative ⁻¹' s
  let F : (Fin d → ℝ) → ℂ := s.indicator (fun _ => (1:ℂ))
  have eq : (fun t : UnitAddTorus (Fin d) => F (representative t)) = B.indicator (fun _ => (1:ℂ)) := by
    funext t
    by_cases ht : representative t ∈ s <;> simp [F,B,ht]
  have h := integral_transport F
  rw [eq,integral_indicator_const _ (representative_measurable hs)] at h
  change _ = _ * ∫ x, s.indicator (fun _ => (1:ℂ)) x ∂torusMeasure d at h
  rw [integral_indicator_const _ hs] at h
  have hr := congrArg Complex.re h
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re,← Complex.ofReal_mul] at hr
  simpa [B,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2*Real.pi)^d)⁻¹),Measure.real] using hr

theorem box_parseval {d : ℕ} {ι : Type} (v : TorusFun d ι) (hv : MemL2 v) (i : ι) :
    HasSum (fun k => ‖FourierNeuralOperator.fourierCoeff v k i‖^2)
      ((((2*Real.pi)^d)⁻¹:ℝ) * ∫ x in torusBox d, (v x i)^2) := by
  let g := fun t : UnitAddTorus (Fin d) => (v (representative t) i : ℂ)
  have realMem : MemLp (fun x => v x i) 2 ((volume : Measure (UnitAddTorus (Fin d))).map representative) := by
    rw [map_representative]
    exact (hv i).smul_measure ENNReal.ofReal_ne_top
  have hg : MemLp g 2 volume := by
    exact Complex.ofRealCLM.comp_memLp' (realMem.comp_of_map representative_measurable.aemeasurable)
  let G := hg.toLp g
  have ae : G =ᵐ[volume] g := hg.coeFn_toLp
  have hc k : UnitAddTorus.mFourierCoeff G k = FourierNeuralOperator.fourierCoeff v k i := by
    rw [← coeff_transport]
    apply integral_congr_ae
    exact ae.mono (fun t ht => congrArg (fun z : ℂ => UnitAddTorus.mFourier (-k) t • z) ht)
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff G
  simp_rw [hc] at h
  convert h using 1
  symm
  calc
    _ = ∫ t, ‖g t‖^2 := integral_congr_ae (ae.mono fun t ht => by rw [ht])
    _ = _ := by
      have q := integral_transport (fun x => (((v x i)^2:ℝ):ℂ))
      have hr := congrArg Complex.re q
      rw [integral_complex_ofReal (f := fun t : UnitAddTorus (Fin d) => (v (representative t) i)^2),
        integral_complex_ofReal (μ := torusMeasure d) (f := fun x => (v x i)^2),← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re] at hr
      simpa [g,Real.norm_eq_abs,sq_abs] using hr
end AetherFourier
end

open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem _root_.solution {d : ℕ} {ιa ιu : Type} [Fintype ιa] [Fintype ιu]
    (σ : ℝ → ℝ) (m : ℕ) (hσm : ContDiff ℝ m σ) (hσL : ∃ L : NNReal, LipschitzWith L σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hm : s < m) (Nhat : FNO d ιa ιu)
    (ε B : ℝ) (hε : 0 < ε) (hB : 0 < B) :
    ∃ Np : PsiFNO d ιa ιu, ∀ a : TorusFun d ιa, MemSobolev s a → ContinuousOn a (torusBox d) →
      sobolevNorm s a ≤ ENNReal.ofReal B →
        l2Norm (Nhat.eval σ a - Np.eval σ a) ≤ ENNReal.ofReal ε := by
  classical
  by_cases hd : d = 0
  · subst d
    have hi (v : TorusFun 0 (Fin Nhat.lift)) : interp 1 v = v := by
      ext x i
      have hbox : freqBox 0 1 = Finset.univ := by ext k; simp [freqBox]
      have hx (j : Fin 0 → Fin (2*1+1)) : gridPoint 1 j = x := Subsingleton.elim _ _
      simp [interp, dft, hbox, fourierChar, pairing, hx, Finset.univ_unique]
    refine ⟨⟨Nhat, 1, by decide⟩, ?_⟩
    intro a ha hc hb
    simp [PsiFNO.eval, FNO.eval, hi, l2Norm]
  have approxBias (δ : ENNReal) (hδ : δ ≠ 0) :
      ∃ b' : Fin Nhat.depth → TorusFun d (Fin Nhat.lift),
        (∀ l, Continuous (b' l)) ∧ (∀ l, MemL2 (b' l)) ∧
        ∀ l i, eLpNorm ((fun x => Nhat.b l x i) - (fun x => b' l x i))
          2 (torusMeasure d) ≤ δ := by
    have one (l : Fin Nhat.depth) (i : Fin Nhat.lift) :=
      (Nhat.b_memL2 l i).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ
    choose g _ herr hcont hmem using one
    exact ⟨fun l x i => g l i x, fun l => continuous_pi (hcont l),
      fun l i => hmem l i, herr⟩
  obtain ⟨L, hL⟩ := hσL
  have biasLayerBound (u b c : (Fin d → ℝ) → ℝ) :
      eLpNorm (fun x => σ (u x + b x) - σ (u x + c x)) 2 (torusMeasure d) ≤
        ‖(L : ℝ)‖ₑ * eLpNorm (b - c) 2 (torusMeasure d) := by
    rw [← eLpNorm_const_smul (L : ℝ)]
    apply eLpNorm_mono
    intro x
    have h := hL.dist_le_mul (u x + b x) (u x + c x)
    simpa [Real.dist_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg L.property] using h
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨gridGram, interpReproduces, ortho, charCont, exactQuadrature, gridEnergy, nodeInterp⟩ := gridTools d
  change ∀ k l : Fin d → ℤ, (((T^d)⁻¹ : ℝ) : ℂ) *
    (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) = if k = l then 1 else 0 at ortho
  obtain ⟨negChar, negCoeff, exhaustive, uniformProj, inputBound⟩ := inputTools (ιa := ιa) s B hs hB charCont ortho
  have negMem (N : ℕ) (k : Fin d → ℤ) (hk : k ∈ freqBox d N) : -k ∈ freqBox d N := by
    simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hk ⊢
    intro j
    specialize hk j
    omega
  have realSynthesis (N : ℕ) (c : (Fin d → ℤ) → ℂ)
      (hc : ∀ k, starRingEnd ℂ (c k) = c (-k)) (x) :
      (((∑ k ∈ freqBox d N, c k * fourierChar k x).re : ℝ) : ℂ) =
      ∑ k ∈ freqBox d N, c k * fourierChar k x := by
    let z := ∑ k ∈ freqBox d N, c k * fourierChar k x
    have hz : starRingEnd ℂ z = z := by
      simp only [z, map_sum, map_mul, hc, negChar]
      exact Finset.sum_nbij' (fun k => -k) (fun k => -k) (negMem N) (negMem N)
        (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun _ _ => rfl)
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hz
    change (z.re : ℂ) = z
    simp [hr]
  have interpPoly (N : ℕ) {ι : Type} (v : TorusFun d ι) : IsTrigPoly N (interp N v) := by
    intro i
    exact ⟨fun k => dft N v k i, realSynthesis N _ (fun k => by
      simp only [dft, map_sum, map_mul, Complex.conj_ofReal, negChar])⟩
  have projPoly (N : ℕ) {ι : Type} (v : TorusFun d ι) : IsTrigPoly N (fourierProj N v) := by
    intro i
    exact ⟨fun k => fourierCoeff v k i, realSynthesis N _ (fun k => negCoeff v k i)⟩
  have subPoly (N : ℕ) {ι : Type} (u v : TorusFun d ι) (hu : IsTrigPoly N u)
      (hv : IsTrigPoly N v) : IsTrigPoly N (u-v) := by
    intro i
    obtain ⟨c, hc⟩ := hu i
    obtain ⟨b, hb⟩ := hv i
    exact ⟨c-b, fun x => by simp only [Pi.sub_apply, Complex.ofReal_sub, hc, hb,
      sub_mul, Finset.sum_sub_distrib]⟩
  have gridComparison (N : ℕ) {ι : Type} (u v : TorusFun d ι) (hv : IsTrigPoly N v) (i : ι) :
      (T^d)⁻¹ * (∫ x in torusBox d, (interp N u x i - v x i)^2) =
        ((2*N+1 : ℝ)^d)⁻¹ * ∑ j : Fin d → Fin (2*N+1), (u (gridPoint N j) i-v (gridPoint N j) i)^2 := by
    have he := gridEnergy N _ (subPoly N _ _ (interpPoly N u) hv) i
    simp only [Pi.sub_apply, nodeInterp, ← Complex.ofReal_pow, integral_complex_ofReal,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_inj] at he
    exact he
  have nodeInBox (N : ℕ) (j : Fin d → Fin (2*N+1)) : gridPoint N j ∈ torusBox d := by
    constructor <;> intro axis
    · dsimp [gridPoint]; positivity
    · change 2*Real.pi*((j axis : ℕ) : ℝ)/(2*N+1) ≤ 2*Real.pi
      apply (div_le_iff₀ (by positivity)).2
      apply mul_le_mul_of_nonneg_left _ Real.two_pi_pos.le
      exact_mod_cast (j axis).isLt.le
  have comparisonBound (N : ℕ) {ι : Type} (u v : TorusFun d ι) (hv : IsTrigPoly N v)
      (i : ι) (δ : ℝ) (hb : ∀ j, |u (gridPoint N j) i - v (gridPoint N j) i| ≤ δ) :
      (∫ x in torusBox d, (interp N u x i - v x i)^2) ≤ T^d * δ^2 := by
    apply (inv_mul_le_iff₀ (pow_pos hT d)).mp
    rw [gridComparison N u v hv i]
    have hq : 0 < (2*(N : ℝ)+1)^d := by positivity
    apply (inv_mul_le_iff₀ hq).2
    calc
      _ ≤ ∑ _j : Fin d → Fin (2*N+1), δ^2 := Finset.sum_le_sum (fun j _ => by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hb j) 2)
      _ = _ := by simp [Fintype.card_fun]
  have polyCont (N : ℕ) {ι : Type} (u : TorusFun d ι) (hu : IsTrigPoly N u) (i : ι) :
      Continuous (fun x => u x i) := by
    obtain ⟨c, hc⟩ := hu i
    have h : Continuous (fun x => (u x i : ℂ)) := by
      simp_rw [hc]
      exact continuous_finsetSum _ fun k _ => continuous_const.mul (charCont k)
    exact Complex.continuous_re.comp h
  have mixedError {ι : Type} (N : ℕ) (a b p : TorusFun d ι) (hc : ContinuousOn a (torusBox d))
      (hpoly : IsTrigPoly N p) (δ : ℝ) (hpoint : ∀ x ∈ torusBox d, ∀ i, |a x i-p x i| ≤ δ)
      (hnode : ∀ node i, |b (gridPoint N node) i-p (gridPoint N node) i| ≤ δ) (i : ι) :
      (∫ x in torusBox d, (a x i-interp N b x i)^2) ≤ 4*T^d*δ^2 := by
    let u := interp N b
    have hp := (polyCont N p hpoly i).continuousOn (s := torusBox d)
    have hu := (polyCont N u (interpPoly N b) i).continuousOn (s := torusBox d)
    have hac := (continuous_apply i).comp_continuousOn hc
    have hbox : volume.real (torusBox d) = T^d := by
      simp only [Measure.real, torusBox, Real.volume_Icc_pi_toReal
        (show (0 : Fin d → ℝ) ≤ (fun _ => 2*Real.pi) from fun _ => Real.two_pi_pos.le),
        Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, T]
    have hsp := comparisonBound N b p hpoly i δ (fun j => hnode j i)
    calc
      _ ≤ ∫ x in torusBox d, 2*δ^2 + 2*(u x i-p x i)^2 := by
        apply setIntegral_mono_on ((hac.sub hu).pow 2 |>.integrableOn_compact isCompact_Icc)
          ((continuousOn_const.add (continuousOn_const.mul ((hu.sub hp).pow 2))).integrableOn_compact isCompact_Icc) measurableSet_Icc
        intro x hx
        have hx' : (a x i - p x i)^2 ≤ δ^2 := by
          simpa using pow_le_pow_left₀ (abs_nonneg _) (hpoint x hx i) 2
        change (a x i-u x i)^2 ≤ 2*δ^2 + 2*(u x i-p x i)^2
        nlinarith [sq_nonneg ((a x i - p x i) + (u x i - p x i))]
      _ = T^d * (2*δ^2) + 2*(∫ x in torusBox d, (u x i-p x i)^2) := by
        have int1 : IntegrableOn (fun _ : Fin d → ℝ => 2*δ^2) (torusBox d) :=
          continuousOn_const.integrableOn_compact isCompact_Icc
        have int2 : IntegrableOn (fun x => 2*(u x i-p x i)^2) (torusBox d) :=
          (continuousOn_const.mul ((hu.sub hp).pow 2)).integrableOn_compact isCompact_Icc
        rw [integral_add int1 int2,
          setIntegral_const, smul_eq_mul, hbox, integral_const_mul]
      _ ≤ _ := by linarith
  have interpolationError {ι : Type} (N : ℕ) (a p : TorusFun d ι) (hc : ContinuousOn a (torusBox d))
      (hpoly : IsTrigPoly N p) (δ : ℝ) (hpoint : ∀ x ∈ torusBox d, ∀ i, |a x i-p x i| ≤ δ) (i : ι) :=
    mixedError N a a p hc hpoly δ hpoint (fun j => hpoint _ (nodeInBox N j)) i
  have uniformInputInterpolation (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N in atTop,
      ∀ a : TorusFun d ιa, MemSobolev s a → ContinuousOn a (torusBox d) →
        sobolevNorm s a ≤ ENNReal.ofReal B → ∀ i,
          (∫ x in torusBox d, (a x i - interp N a x i)^2) ≤ 4*T^d*δ^2 := by
    filter_upwards [uniformProj δ hδ] with N hN
    intro a ha hc hb i
    exact interpolationError N a _ hc (projPoly N a) δ (hN a ha.1 hc hb) i
  have charNorm (k : Fin d → ℤ) (x) : ‖fourierChar k x‖ = 1 := by
    simp [fourierChar, Complex.norm_exp_ofReal_mul_I]
  have sampledCoeff (N : ℕ) {ι : Type} (u : TorusFun d ι) (k) (hk : k ∈ freqBox d N) (i : ι) :
      fourierCoeff (interp N u) k i = dft N u k i := by
    rw [exactQuadrature N _ (interpPoly N u) i k hk]
    simp only [dft, nodeInterp]
  have coeffStability (N : ℕ) {ι : Type} (u v : TorusFun d ι) (k) (i : ι) (δ : ℝ)
      (hb : ∀ j, |u (gridPoint N j) i-v (gridPoint N j) i| ≤ δ) :
      ‖dft N u k i - dft N v k i‖ ≤ δ := by
    simp only [dft, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub]
    have hq : 0 < (2*(N : ℝ)+1)^d := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq)]
    apply (inv_mul_le_iff₀ hq).2
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin d → Fin (2*N+1), δ := Finset.sum_le_sum fun j _ => by
        simpa only [norm_mul, charNorm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] using hb j
      _ = _ := by simp [Fintype.card_fun]
  have multiplierStability (n W : ℕ) (P : (Fin d → ℤ) → Matrix (Fin n) (Fin n) ℂ)
      (u v : TorusFun d (Fin n)) (δ : ℝ) (hb : ∀ k ∈ freqBox d W, ∀ j,
        ‖fourierCoeff u k j-fourierCoeff v k j‖ ≤ δ) (x i) :
      |fourierMultiplier W P u x i - fourierMultiplier W P v x i| ≤
        (∑ k ∈ freqBox d W, ∑ j, ‖P k i j‖)*δ := by
    unfold fourierMultiplier
    rw [← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    simp only [← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    simpa only [norm_mul, charNorm, mul_one] using
      mul_le_mul_of_nonneg_left (hb k hk j) (norm_nonneg (P k i j))
  have sampledLayerStability (Nhat : FNO d ιa ιu) (N : ℕ) (hN : Nhat.modes ≤ N) (l : Fin Nhat.depth)
      (u v : TorusFun d (Fin Nhat.lift)) (δ : ℝ)
      (hb : ∀ node i, |u (gridPoint N node) i-v (gridPoint N node) i| ≤ δ)
      (node : Fin d → Fin (2*N+1)) (i : Fin Nhat.lift) :
      |interp N (Nhat.layer σ l (interp N u)) (gridPoint N node) i -
       interp N (Nhat.layer σ l (interp N v)) (gridPoint N node) i| ≤
        L * ((∑ j, |Nhat.W l i j|) + ∑ k ∈ freqBox d Nhat.modes, ∑ j, ‖Nhat.P l k i j‖)*δ := by
    have cf k (hk : k ∈ freqBox d Nhat.modes) j :
        ‖fourierCoeff (interp N u) k j-fourierCoeff (interp N v) k j‖ ≤ δ := by
      have hk' : k ∈ freqBox d N := by
        simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
        intro axis
        specialize hk axis
        omega
      rw [sampledCoeff N u k hk', sampledCoeff N v k hk']
      exact coeffStability N u v k j δ (fun p => hb p j)
    have hm := multiplierStability _ _ (Nhat.P l) _ _ δ cf (gridPoint N node) i
    have hw : |(Nhat.W l).mulVec (interp N u (gridPoint N node)) i -
        (Nhat.W l).mulVec (interp N v (gridPoint N node)) i| ≤ (∑ j, |Nhat.W l i j|)*δ := by
      simp only [Matrix.mulVec, dotProduct, nodeInterp, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      simpa only [abs_mul] using mul_le_mul_of_nonneg_left (hb node j) (abs_nonneg (Nhat.W l i j))
    simp only [nodeInterp, FNO.layer]
    apply (show |σ _ - σ _| ≤ (L : ℝ)*|_ - _| from hL.dist_le_mul _ _).trans
    rw [mul_assoc, add_mul]
    apply mul_le_mul_of_nonneg_left _ L.property
    rw [show ∀ a b c e f : ℝ, a+b+c-(e+b+f) = (a-e)+(c-f) from fun _ _ _ _ _ => by ring]
    exact (abs_add_le _ _).trans (add_le_add hw hm)
  have continuousCoeffStability {ι : Type} (u v : TorusFun d ι) (k) (i : ι) (δ : ℝ)
      (hu : ContinuousOn (fun x => u x i) (torusBox d))
      (hv : ContinuousOn (fun x => v x i) (torusBox d))
      (hb : ∀ x ∈ torusBox d, |u x i-v x i| ≤ δ) :
      ‖fourierCoeff u k i-fourierCoeff v k i‖ ≤ δ := by
    have hbox : volume.real (torusBox d) = T^d := by
      simp only [Measure.real, torusBox, Real.volume_Icc_pi_toReal
        (show (0 : Fin d → ℝ) ≤ (fun _ => 2*Real.pi) from fun _ => Real.two_pi_pos.le),
        Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, T]
    have intg (w : TorusFun d ι) (hw : ContinuousOn (fun x => w x i) (torusBox d)) :
        IntegrableOn (fun x => (w x i : ℂ) * fourierChar (-k) x) (torusBox d) :=
      ((Complex.continuous_ofReal.comp_continuousOn hw).mul (charCont _).continuousOn).integrableOn_compact isCompact_Icc
    simp only [fourierCoeff, ← mul_sub, ← integral_sub (intg u hu) (intg v hv), ← sub_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    change |(T^d)⁻¹| * _ ≤ δ
    rw [abs_of_pos (inv_pos.mpr (pow_pos hT d))]
    apply (inv_mul_le_iff₀ (pow_pos hT d)).2
    rw [mul_comm, ← hbox]
    apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    intro x hx
    simpa only [norm_mul, charNorm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hb x hx
  have quadratureBound (N : ℕ) {ι : Type} (u p : TorusFun d ι) (hp : IsTrigPoly N p)
      (k) (hk : k ∈ freqBox d N) (i : ι) (δ : ℝ)
      (hu : ContinuousOn (fun x => u x i) (torusBox d))
      (hb : ∀ x ∈ torusBox d, |u x i-p x i| ≤ δ) :
      ‖fourierCoeff u k i-fourierCoeff (interp N u) k i‖ ≤ 2*δ := by
    rw [sampledCoeff N u k hk i]
    have hc := continuousCoeffStability u p k i δ hu (polyCont N p hp i).continuousOn hb
    have hdft := coeffStability N u p k i δ (fun j => hb _ (nodeInBox N j))
    rw [← exactQuadrature N p hp i k hk, norm_sub_rev] at hdft
    have tri := dist_triangle (fourierCoeff u k i) (fourierCoeff p k i) (dft N u k i)
    simp only [dist_eq_norm] at tri
    linarith
  have layerConsistency (Nhat : FNO d ιa ιu) (N : ℕ) (hN : Nhat.modes ≤ N) (l : Fin Nhat.depth)
      (u p : TorusFun d (Fin Nhat.lift)) (hp : IsTrigPoly N p) (δ : ℝ)
      (hu : ContinuousOn u (torusBox d)) (hb : ∀ x ∈ torusBox d, ∀ i, |u x i-p x i| ≤ δ)
      (node : Fin d → Fin (2*N+1)) (i : Fin Nhat.lift) :
      |Nhat.layer σ l u (gridPoint N node) i - interp N (Nhat.layer σ l (interp N u)) (gridPoint N node) i| ≤
        L*((∑ k ∈ freqBox d Nhat.modes, ∑ j, ‖Nhat.P l k i j‖)*(2*δ)) := by
    have cf k (hk : k ∈ freqBox d Nhat.modes) j := quadratureBound N u p hp k
      (by simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
          intro axis; specialize hk axis; omega) j δ
      ((continuous_apply j).comp_continuousOn hu) (fun x hx => hb x hx j)
    have hn : interp N u (gridPoint N node) = u (gridPoint N node) := funext (nodeInterp N u node)
    simp only [nodeInterp, FNO.layer, hn]
    apply (show |σ _ - σ _| ≤ (L : ℝ)*|_ - _| from hL.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ L.property
    rw [add_sub_add_left_eq_sub]
    exact multiplierStability _ _ _ _ _ _ cf _ _
  have projCoeff {ι : Type} (v : TorusFun d ι) (N) (l) (i : ι) :
      fourierCoeff (fourierProj N v) l i = if l ∈ freqBox d N then fourierCoeff v l i else 0 := by
    have expansion (x) := realSynthesis N _ (fun k => negCoeff v k i) x
    change ∀ x, (fourierProj N v x i : ℂ) = _ at expansion
    unfold fourierCoeff at ⊢
    simp_rw [expansion, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      rw [Finset.mul_sum]
      change (∑ k ∈ freqBox d N, (((T^d)⁻¹ : ℝ) : ℂ) * (fourierCoeff v k i * _)) = _
      simp_rw [mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (fourierCoeff v _ i), ortho]
      simp only [fourierCoeff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    · intro k _
      exact ((continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc)
  have polyL2 {ι : Type} (N : ℕ) (v : TorusFun d ι) (hv : IsTrigPoly N v) : MemL2 v := by
    intro i
    have hc := polyCont N v hv i
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
      ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have coeffSub {ι : Type} (u v : TorusFun d ι) (hu : MemL2 u) (hv : MemL2 v) (k i) :
      fourierCoeff (u-v) k i = fourierCoeff u k i-fourierCoeff v k i := by
    letI : IsFiniteMeasure (torusMeasure d) := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    have hint (w : TorusFun d ι) (hw : MemL2 w) :
        IntegrableOn (fun x => (w x i : ℂ) * fourierChar (-k) x) (torusBox d) :=
      ((hw i).integrable (by norm_num)).ofReal.mul_bdd (charCont (-k)).aestronglyMeasurable
        (c := 1) (ae_of_all _ fun x => (charNorm _ _).le)
    simp only [fourierCoeff, Pi.sub_apply, Complex.ofReal_sub, sub_mul]
    rw [integral_sub (hint u hu) (hint v hv), mul_sub]
  have biasSmoothing (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop,
      ∀ l i, (T^d)⁻¹ * (∫ x in torusBox d, (Nhat.b l x i-fourierProj N (Nhat.b l) x i)^2) < δ := by
    apply Filter.eventually_all.2
    intro l
    apply Filter.eventually_all.2
    intro i
    let v := Nhat.b l
    let energy (k : Fin d → ℤ) := ‖fourierCoeff v k i‖^2
    have limit := (tendsto_tsum_compl_atTop_zero energy).comp exhaustive
    filter_upwards [(tendsto_order.mp limit).2 _ hδ] with N hN
    let p := fourierProj N v
    have hp : MemL2 p := polyL2 N p (projPoly N v)
    have hv := Nhat.b_memL2 l
    have hm : MemL2 (v-p) := fun j => (hv j).sub (hp j)
    have hs := (AetherFourier.box_parseval (v-p) hm i).tsum_eq
    change (T^d)⁻¹ * (∫ x in torusBox d, ((v-p) x i)^2) < δ
    rw [← hs]
    change (∑' k : {k // k ∉ freqBox d N}, energy k.val) < δ at hN
    apply lt_of_eq_of_lt _ hN
    change _ = ∑' k : {k // k ∈ {k | k ∉ freqBox d N}}, energy k.val
    rw [tsum_subtype]
    apply tsum_congr
    intro k
    by_cases hk : k ∈ freqBox d N <;>
      simp [coeffSub v p hv hp, p, projCoeff, hk, Set.indicator, energy]
  let Band (N : ℕ) (f : (Fin d → ℝ) → ℝ) := ∃ c : (Fin d → ℤ) → ℂ,
    ∀ x, (f x : ℂ) = ∑ k ∈ freqBox d N, c k * fourierChar k x
  have bandUp {M N : ℕ} (h : M ≤ N) {f} (hf : Band M f) : Band N f := by
    obtain ⟨c,hc⟩ := hf
    have hsub : freqBox d M ⊆ freqBox d N := by
      intro k hk
      simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
      intro axis; specialize hk axis; omega
    refine ⟨fun k => if k ∈ freqBox d M then c k else 0, fun x => ?_⟩
    rw [hc, ← Finset.sum_subset hsub (f := fun k => (if k ∈ freqBox d M then c k else 0) * fourierChar k x)
      (fun k _ hk => by simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  have bandRealPart (N : ℕ) (c : (Fin d → ℤ) → ℂ) : Band N (fun x => (∑ k ∈ freqBox d N, c k * fourierChar k x).re) := by
    refine ⟨fun k => (c k + starRingEnd ℂ (c (-k)))/2, fun x => ?_⟩
    rw [Complex.re_eq_add_conj]
    simp only [map_sum, map_mul, negChar]
    have hr : ∑ k ∈ freqBox d N, starRingEnd ℂ (c k) * fourierChar (-k) x =
        ∑ k ∈ freqBox d N, starRingEnd ℂ (c (-k)) * fourierChar k x :=
      Finset.sum_nbij' (fun k => -k) (fun k => -k) (negMem N) (negMem N)
        (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun k _ => by simp)
    rw [hr, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have multiplierPoly (n W : ℕ) (P : (Fin d → ℤ) → Matrix (Fin n) (Fin n) ℂ) (u : TorusFun d (Fin n)) :
      IsTrigPoly W (fourierMultiplier W P u) := by
    intro i
    simpa only [Band, Finset.sum_mul, fourierMultiplier] using bandRealPart W (fun k => ∑ j, P k i j * fourierCoeff u k j)
  have nonlinearApprox (N : ℕ) (R δ : ℝ) (hδ : 0 < δ) : ∃ M : ℕ, ∀ f,
      Band N f → (∀ x ∈ torusBox d, |f x| ≤ R) → ∃ g, Band M g ∧
        ∀ x ∈ torusBox d, |σ (f x)-g x| ≤ δ := by
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-R) R σ hL.continuous.continuousOn δ hδ
    obtain ⟨M,hM⟩ := polynomialClosure (d := d) N q
    exact ⟨M, fun f hf hb => ⟨_, hM f hf, fun x hx => by
      rw [abs_sub_comm]; exact (hq _ (abs_le.mp (hb x hx))).le⟩⟩
  let Approx {A : Type} (u : A → (Fin d → ℝ) → ℝ) :=
    ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∃ R : ℝ, ∀ a, ∃ p, Band M p ∧
      (∀ x ∈ torusBox d, |p x| ≤ R) ∧ ∀ x ∈ torusBox d, |u a x-p x| ≤ η
  have approxBound {A : Type} {u : A → (Fin d → ℝ) → ℝ} (hu : Approx u) :
      ∃ R : ℝ, ∀ a x, x ∈ torusBox d → |u a x| ≤ R := by
    obtain ⟨M,R,h⟩ := hu 1 zero_lt_one
    refine ⟨1+R, fun a x hx => ?_⟩
    obtain ⟨p,_,hp,he⟩ := h a
    have ht := abs_add_le (u a x-p x) (p x)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add (he x hx) (hp x hx))
  have exactApprox {A : Type} {u : A → (Fin d → ℝ) → ℝ} (M : ℕ) (R : ℝ)
      (hu : ∀ a, Band M (u a)) (hb : ∀ a x, x ∈ torusBox d → |u a x| ≤ R) : Approx u := by
    intro η hη
    exact ⟨M,R,fun a => ⟨u a, hu a, hb a, fun x _ => by simpa using hη.le⟩⟩
  have approxAdd {A : Type} {u v : A → (Fin d → ℝ) → ℝ} (hu : Approx u) (hv : Approx v) :
      Approx (fun a x => u a x+v a x) := by
    intro η hη
    obtain ⟨M,R,hm⟩ := hu (η/2) (half_pos hη)
    obtain ⟨N,S,hn⟩ := hv (η/2) (half_pos hη)
    refine ⟨max M N, R+S, fun a => ?_⟩
    obtain ⟨p,hp,hpR,hpu⟩ := hm a
    obtain ⟨q,hq,hqS,hqv⟩ := hn a
    obtain ⟨c,hc⟩ := bandUp (le_max_left M N) hp
    obtain ⟨b,hb⟩ := bandUp (le_max_right M N) hq
    refine ⟨fun x => p x+q x, ⟨c+b, fun x => by simp only [Complex.ofReal_add, Pi.add_apply, hc, hb, add_mul, Finset.sum_add_distrib]⟩,
      fun x hx => (abs_add_le _ _).trans (add_le_add (hpR x hx) (hqS x hx)), fun x hx => ?_⟩
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hpu x hx) (hqv x hx)).trans_eq (add_halves η))
  have approxScalar {A : Type} {u : A → (Fin d → ℝ) → ℝ} (hu : Approx u) (r : ℝ) :
      Approx (fun a x => r*u a x) := by
    intro η hη
    have hz : 0 < |r|+1 := by positivity
    obtain ⟨M,R,hm⟩ := hu (η/(|r|+1)) (div_pos hη hz)
    refine ⟨M, |r| * R, fun a => ?_⟩
    obtain ⟨p,⟨c,hc⟩,hp,he⟩ := hm a
    refine ⟨fun x => r*p x, ⟨fun k => (r : ℂ)*c k, fun x => by simp only [Complex.ofReal_mul, hc, Finset.mul_sum, mul_assoc]⟩,
      fun x hx => by simpa only [abs_mul] using mul_le_mul_of_nonneg_left (hp x hx) (abs_nonneg r), fun x hx => ?_⟩
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ (|r|+1)*(η/(|r|+1)) := mul_le_mul (by linarith) (he x hx) (abs_nonneg _) hz.le
      _ = η := by field_simp
  have approxSigma {A : Type} {u : A → (Fin d → ℝ) → ℝ} (hu : Approx u) : Approx (fun a x => σ (u a x)) := by
    intro η hη
    let ζ := η/((L:ℝ)+2)
    have hζ : 0 < ζ := by dsimp [ζ]; positivity
    obtain ⟨M,R,hm⟩ := hu ζ hζ
    obtain ⟨N,hn⟩ := nonlinearApprox M R ζ hζ
    refine ⟨N, |σ 0|+(L:ℝ)*R+ζ, fun a => ?_⟩
    obtain ⟨p,hp,hb,he⟩ := hm a
    obtain ⟨q,hq,herr⟩ := hn p hp hb
    refine ⟨q,hq,fun x hx => ?_,fun x hx => ?_⟩
    · have H : |σ (p x)-σ 0| ≤ (L:ℝ)*R := by
        simpa only [Real.dist_eq, sub_zero] using (hL.dist_le_mul (p x) 0).trans (by
          rw [Real.dist_eq, sub_zero]; exact mul_le_mul_of_nonneg_left (hb x hx) L.property)
      have H' := abs_add_le (σ (p x)-σ 0) (σ 0)
      have Hq := abs_sub_le (q x) (σ (p x)) 0
      rw [sub_zero, sub_zero, abs_sub_comm (q x)] at Hq
      rw [sub_add_cancel] at H'
      linarith [herr x hx]
    · have H : |σ (u a x)-σ (p x)| ≤ (L:ℝ)*ζ := (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (he x hx) L.property)
      have H' := (abs_sub_le (σ (u a x)) (σ (p x)) (q x)).trans (add_le_add H (herr x hx))
      have heq : ((L:ℝ)+2)*ζ = η := by dsimp [ζ]; field_simp
      nlinarith
  have matrixApprox {A ι κ : Type} [Fintype ι] (C : Matrix κ ι ℝ) (u : A → TorusFun d ι)
      (hu : ∀ j, Approx (fun a x => u a x j)) (i : κ) : Approx (fun a x => C.mulVec (u a x) i) := by
    have hsum (S : Finset ι) : Approx (fun a x => ∑ j ∈ S, C i j*u a x j) := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact exactApprox 0 0 (fun _ => ⟨0, fun _ => by simp⟩) (fun _ _ _ => by simp)
      | insert j S hj ih =>
        simp only [Finset.sum_insert hj]
        exact approxAdd (approxScalar (hu j) (C i j)) ih
    exact hsum Finset.univ
  have layerRegular {A : Type} (net : FNO d ιa ιu) (l : Fin net.depth) (K : ℕ) (hK : IsTrigPoly K (net.b l))
      (u : A → TorusFun d (Fin net.lift)) (hc : ∀ a, ContinuousOn (u a) (torusBox d))
      (hu : ∀ j, Approx (fun a x => u a x j)) :
      (∀ a, ContinuousOn (net.layer σ l (u a)) (torusBox d)) ∧
      ∀ j, Approx (fun a x => net.layer σ l (u a) x j) := by
    let mult a := fourierMultiplier net.modes (net.P l) (u a)
    have hp a := multiplierPoly _ net.modes (net.P l) (u a)
    constructor
    · intro a
      apply continuousOn_pi.2
      intro i
      apply hL.continuous.comp_continuousOn
      apply ContinuousOn.add _ (polyCont _ _ (hp a) i).continuousOn
      apply ContinuousOn.add _ (polyCont K _ hK i).continuousOn
      change ContinuousOn (fun x => ∑ j, net.W l i j*u a x j) (torusBox d)
      apply continuousOn_finsetSum _
      intro j _
      exact continuousOn_const.mul ((continuous_apply j).comp_continuousOn (hc a))
    choose R hR using fun j => approxBound (hu j)
    let cap := ∑ j, |R j|
    have bound (j : Fin net.lift) : R j ≤ cap := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    let zeroField : TorusFun d (Fin net.lift) := 0
    have cz (k : Fin d → ℤ) (j : Fin net.lift) : fourierCoeff zeroField k j = 0 := by simp [fourierCoeff,zeroField]
    have cf a k (_ : k ∈ freqBox d net.modes) j : ‖fourierCoeff (u a) k j-fourierCoeff zeroField k j‖ ≤ cap := by
      apply continuousCoeffStability (u a) zeroField k j cap ((continuous_apply j).comp_continuousOn (hc a)) continuousOn_const
      intro x hx
      simpa [zeroField] using (hR j a x hx).trans (bound j)
    intro i
    have hMult : Approx (fun a x => mult a x i) := by
      apply exactApprox net.modes ((∑ k ∈ freqBox d net.modes, ∑ j, ‖net.P l k i j‖)*cap)
        (fun a => hp a i)
      intro a x _
      have h := multiplierStability _ _ (net.P l) _ _ _ (cf a) x i
      have mz : fourierMultiplier net.modes (net.P l) zeroField x i = 0 := by simp [fourierMultiplier,cz]
      simpa only [mult, mz, sub_zero] using h
    obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn ((polyCont K _ hK i).continuousOn (s := torusBox d))
    have hb : Approx (fun (_ : A) x => net.b l x i) := exactApprox K S (fun _ => hK i) (fun _ => hS)
    exact approxSigma (approxAdd (approxAdd (matrixApprox _ u hu i) hb) hMult)
  have nonlinearInterpolation {ι : Type} (K : ℕ) (R δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop,
      ∀ f : TorusFun d ι, IsTrigPoly K f → (∀ x ∈ torusBox d, ∀ i, |f x i| ≤ R) → ∀ i,
        (∫ x in torusBox d, (σ (f x i)-interp N (fun y j => σ (f y j)) x i)^2) ≤ 4*T^d*δ^2 := by
    obtain ⟨M,hM⟩ := nonlinearApprox K R δ hδ
    filter_upwards [eventually_ge_atTop M] with N hN
    intro f hf hR i
    choose g hg herr using fun j => hM (fun x => f x j) (hf j) (fun x hx => hR x hx j)
    have hc : Continuous (fun x j => σ (f x j)) := continuous_pi fun j => hL.continuous.comp (polyCont K f hf j)
    apply interpolationError N _ (fun x j => g j x) hc.continuousOn _ δ (fun x hx j => herr j x hx) i
    intro j
    obtain ⟨c,hc'⟩ := hg j
    refine ⟨fun k => if k ∈ freqBox d M then c k else 0, fun x => ?_⟩
    have hsub : freqBox d M ⊆ freqBox d N := by
      intro k hk
      simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
      intro axis
      specialize hk axis; omega
    rw [hc', ← Finset.sum_subset hsub (f := fun k => (if k ∈ freqBox d M then c k else 0) * fourierChar k x)
      (fun k _ hk => by simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  have propagateNodes {A : Type} (net : FNO d ιa ιu) (init : A → TorusFun d (Fin net.lift)) :
      let state (ls : List (Fin net.depth)) (a : A) := ls.foldl (fun v l => net.layer σ l v) (init a)
      let raw (N : ℕ) (ls : List (Fin net.depth)) (a : A) := ls.foldl (fun v l => net.layer σ l (interp N v)) (init a)
      (∀ ls a, ContinuousOn (state ls a) (torusBox d)) →
      (∀ ls (η : ℝ), 0 < η → ∀ᶠ N : ℕ in atTop, ∀ a, ∃ p : TorusFun d (Fin net.lift),
        IsTrigPoly N p ∧ ∀ x ∈ torusBox d, ∀ i, |state ls a x i-p x i| ≤ η) →
      ∀ ls (δ : ℝ), 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ a node i,
        |state ls a (gridPoint N node) i-raw N ls a (gridPoint N node) i| ≤ δ := by
    intro state raw hc ha ls
    induction ls using List.reverseRecOn with
    | nil => intro δ hδ; exact Filter.Eventually.of_forall fun N a node i => by simpa [state, raw] using hδ.le
    | append_singleton ls l ih =>
      intro δ hδ
      suffices H : ∀ᶠ N : ℕ in atTop, ∀ i a node,
          |state (ls++[l]) a (gridPoint N node) i-raw N (ls++[l]) a (gridPoint N node) i| ≤ δ by
        filter_upwards [H] with N hN a node i using hN i a node
      apply Filter.eventually_all.2
      intro i
      let w := ∑ j, |net.W l i j|
      let b := ∑ k ∈ freqBox d net.modes, ∑ j, ‖net.P l k i j‖
      let C := (L : ℝ)*(w+3*b)
      have hC : 0 ≤ C := by dsimp [C,w,b]; positivity
      let η := δ/(C+1)
      have hη : 0 < η := div_pos hδ (by positivity)
      filter_upwards [ih η hη, ha ls η hη, eventually_ge_atTop net.modes] with N hprev hpoly hN
      intro a node
      obtain ⟨p,hp,herr⟩ := hpoly a
      have h₁ := layerConsistency net N hN l (state ls a) p hp η (hc ls a) herr node i
      have h₂ := sampledLayerStability net N hN l (state ls a) (raw N ls a) η (hprev a) node i
      simp only [nodeInterp] at h₁ h₂
      change |net.layer σ l (state ls a) (gridPoint N node) i - _| ≤ (L : ℝ)*(b*(2*η)) at h₁
      change |_ - net.layer σ l (interp N (raw N ls a)) (gridPoint N node) i| ≤ (L : ℝ)*(w+b)*η at h₂
      simp only [state, raw, List.foldl_append, List.foldl_cons, List.foldl_nil]
      apply (abs_sub_le _ (net.layer σ l (interp N (state ls a)) (gridPoint N node) i) _).trans
      apply (add_le_add h₁ h₂).trans
      calc
        _ = C*η := by dsimp [C]; ring
        _ ≤ (C+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
        _ = δ := by dsimp [η]; field_simp
  let Inputs := {a : TorusFun d ιa // MemL2 a ∧ ContinuousOn a (torusBox d) ∧ sobolevNorm s a ≤ ENNReal.ofReal B}
  have smoothHidden (net : FNO d ιa ιu) (K : ℕ) (hK : ∀ l, IsTrigPoly K (net.b l)) :
      let init (a : Inputs) : TorusFun d (Fin net.lift) := fun x => net.R.mulVec (a.val x)
      let state (ls : List (Fin net.depth)) (a : Inputs) := ls.foldl (fun v l => net.layer σ l v) (init a)
      let raw (N : ℕ) (ls : List (Fin net.depth)) (a : Inputs) := ls.foldl (fun v l => net.layer σ l (interp N v)) (init a)
      ∀ ls (η : ℝ), 0 < η → ∀ᶠ N : ℕ in atTop, ∀ a i,
        (∫ x in torusBox d, (state ls a x i-interp N (raw N ls a) x i)^2) ≤ 4*T^d*η^2 := by
    intro init state raw
    obtain ⟨R,hR⟩ := inputBound
    have hbase (i : ιa) : Approx (fun (a : Inputs) x => a.val x i) := by
      intro η hη
      obtain ⟨M,hM⟩ := (uniformProj η hη).exists
      refine ⟨M,R+η,fun a => ?_⟩
      have herr := hM a.val a.property.1 a.property.2.1 a.property.2.2
      refine ⟨fun x => fourierProj M a.val x i, projPoly M a.val i, fun x hx => ?_, fun x hx => herr x hx i⟩
      have ht := abs_sub_le (fourierProj M a.val x i) (a.val x i) 0
      rw [sub_zero, sub_zero, abs_sub_comm (fourierProj _ _ _ _)] at ht
      linarith [hR a.val a.property.1 a.property.2.1 a.property.2.2 x hx i,herr x hx i]
    have regular (ls : List (Fin net.depth)) : (∀ a, ContinuousOn (state ls a) (torusBox d)) ∧
        ∀ i, Approx (fun a x => state ls a x i) := by
      induction ls using List.reverseRecOn with
      | nil =>
        constructor
        · intro a
          apply continuousOn_pi.2
          intro i
          change ContinuousOn (fun x => ∑ j, net.R i j*a.val x j) (torusBox d)
          apply continuousOn_finsetSum _
          intro j _
          exact continuousOn_const.mul ((continuous_apply j).comp_continuousOn a.property.2.1)
        · exact fun i => matrixApprox net.R (fun (a : Inputs) => a.val) hbase i
      | append_singleton ls l ih =>
        simpa only [state, List.foldl_append, List.foldl_cons, List.foldl_nil] using
          layerRegular net l K (hK l) (state ls) ih.1 ih.2
    have ready ls (η : ℝ) (hη : 0 < η) : ∀ᶠ N : ℕ in atTop, ∀ a : Inputs, ∃ p : TorusFun d (Fin net.lift),
        IsTrigPoly N p ∧ ∀ x ∈ torusBox d, ∀ i, |state ls a x i-p x i| ≤ η := by
      choose M R hM using fun i => (regular ls).2 i η hη
      filter_upwards [Filter.eventually_all.2 (fun i => eventually_ge_atTop (M i))] with N hN a
      choose p hp _ herr using fun i => hM i a
      exact ⟨fun x i => p i x, fun i => bandUp (hN i) (hp i), fun x hx i => herr i x hx⟩
    intro ls η hη
    have hn := propagateNodes net init (fun ls => (regular ls).1) ready ls (η/2) (half_pos hη)
    filter_upwards [hn, ready ls (η/2) (half_pos hη)] with N hnode hpoly a i
    obtain ⟨p,hp,he⟩ := hpoly a
    apply mixedError N (state ls a) (raw N ls a) p ((regular ls).1 a) hp η
      (fun x hx j => (he x hx j).trans (half_le_self hη.le)) _ i
    intro node j
    have H := hnode a node j
    change |state ls a (gridPoint N node) j-raw N ls a (gridPoint N node) j| ≤ η/2 at H
    rw [abs_sub_comm] at H
    exact (abs_sub_le _ (state ls a (gridPoint N node) j) _).trans
      ((add_le_add H (he _ (nodeInBox N node) j)).trans_eq (add_halves η))
  let μ := torusMeasure d
  letI : IsFiniteMeasure μ := ⟨by change (torusMeasure d) Set.univ < ⊤; rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  let size (f : (Fin d → ℝ) → ℝ) := lpNorm f 2 μ
  have sizeSq (f : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 μ) : (size f)^2 = ∫ x, (f x)^2 ∂μ := by
    dsimp [size]
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have coeffL2 {ι : Type} (u v : TorusFun d ι) (hu : MemL2 u) (hv : MemL2 v) (k i) :
      ‖fourierCoeff u k i-fourierCoeff v k i‖ ≤ Real.sqrt ((T^d)⁻¹) * size (fun x => u x i-v x i) := by
    have hdiff : MemL2 (u-v) := fun j => (hu j).sub (hv j)
    have hp := AetherFourier.box_parseval _ hdiff i
    have h := (hp.summable.le_tsum k (fun j _ => sq_nonneg _)).trans_eq hp.tsum_eq
    rw [coeffSub u v hu hv] at h
    have sq := sizeSq _ (hdiff i)
    simp only [Pi.sub_apply] at sq
    have hz : 0 ≤ size (fun x => u x i-v x i) := lpNorm_nonneg
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hz)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), sq]
    exact h
  have scaleTolerance (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) : ∃ r : ℝ, 0 < r ∧ C*r ≤ η := by
    have hc : 0 < C+1 := by positivity
    refine ⟨η/(C+1), div_pos hη hc, ?_⟩
    calc
      _ ≤ (C+1)*(η/(C+1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  let Close {A : Type} (u : A → (Fin d → ℝ) → ℝ) (v : ℕ → A → (Fin d → ℝ) → ℝ) :=
    (∀ a, MemLp (u a) 2 μ) ∧ (∀ D a, MemLp (v D a) 2 μ) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop, ∀ a, size (u a-v D a) ≤ η
  have closeSelf {A : Type} (u : A → (Fin d → ℝ) → ℝ) (hu : ∀ a, MemLp (u a) 2 μ) : Close u (fun _ => u) :=
    ⟨hu, fun _ => hu, fun _ hη => Filter.Eventually.of_forall fun _ _ => by simpa [size] using hη.le⟩
  have closeAdd {A : Type} {u w : A → (Fin d → ℝ) → ℝ} {v z : ℕ → A → (Fin d → ℝ) → ℝ}
      (hu : Close u v) (hw : Close w z) : Close (fun a => u a+w a) (fun D a => v D a+z D a) := by
    refine ⟨fun a => (hu.1 a).add (hw.1 a),fun D a => (hu.2.1 D a).add (hw.2.1 D a),?_⟩
    intro η hη
    filter_upwards [hu.2.2 (η/2) (half_pos hη),hw.2.2 (η/2) (half_pos hη)] with D hD hE a
    rw [add_sub_add_comm]
    exact (lpNorm_add_le ((hu.1 a).sub (hu.2.1 D a)) (by norm_num)).trans
      ((add_le_add (hD a) (hE a)).trans_eq (add_halves η))
  have closeSmul {A : Type} {u : A → (Fin d → ℝ) → ℝ} {v : ℕ → A → (Fin d → ℝ) → ℝ}
      (hu : Close u v) (r : ℝ) : Close (fun a => r • u a) (fun D a => r • v D a) := by
    refine ⟨fun a => (hu.1 a).const_smul r, fun D a => (hu.2.1 D a).const_smul r, ?_⟩
    intro η hη
    obtain ⟨τ,hτ,ht⟩ := scaleTolerance |r| η (abs_nonneg r) hη
    filter_upwards [hu.2.2 τ hτ] with D hD a
    simp only [← smul_sub, size, lpNorm_const_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hD a) (abs_nonneg r)).trans ht
  have closeMatrix {A ι κ : Type} [Fintype ι] (C : Matrix κ ι ℝ) (u : A → TorusFun d ι)
      (v : ℕ → A → TorusFun d ι) (hu : ∀ j, Close (fun a x => u a x j) (fun D a x => v D a x j)) (i : κ) :
      Close (fun a x => C.mulVec (u a x) i) (fun D a x => C.mulVec (v D a x) i) := by
    have hsum (S : Finset ι) : Close (fun a x => ∑ j ∈ S, C i j*u a x j) (fun D a x => ∑ j ∈ S, C i j*v D a x j) := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact closeSelf _ (fun _ => memLp_const (0 : ℝ))
      | insert j S hj ih => simp only [Finset.sum_insert hj]; exact closeAdd (closeSmul (hu j) (C i j)) ih
    exact hsum Finset.univ
  have sigmaMem (f : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 μ) : MemLp (fun x => σ (f x)) 2 μ := by
    let g x := σ x-σ 0
    have hg : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun x y => by
      simpa [g,Real.dist_eq] using hL.dist_le_mul x y
    have hg' := hg.comp_memLp (show g 0 = 0 by simp [g]) hf
    simpa [Function.comp_def,Pi.add_def,g] using hg'.add (memLp_const (σ 0))
  have closeSigma {A : Type} {u : A → (Fin d → ℝ) → ℝ} {v : ℕ → A → (Fin d → ℝ) → ℝ} (hu : Close u v) :
      Close (fun a x => σ (u a x)) (fun D a x => σ (v D a x)) := by
    refine ⟨fun a => sigmaMem _ (hu.1 a), fun D a => sigmaMem _ (hu.2.1 D a), ?_⟩
    intro η hη
    obtain ⟨τ,hτ,ht⟩ := scaleTolerance L η L.property hη
    filter_upwards [hu.2.2 τ hτ] with D hD a
    let w := u a-v D a
    have hw : MemLp w 2 μ := (hu.1 a).sub (hu.2.1 D a)
    have H : size ((fun x => σ (u a x))-(fun x => σ (v D a x))) ≤ size ((L:ℝ) • |w|) := by
      apply lpNorm_mono_real (hw.norm.const_smul (L:ℝ))
      intro x
      exact hL.dist_le_mul _ _
    apply H.trans
    simp only [size, lpNorm_const_smul, lpNorm_abs hw.1, Real.norm_eq_abs, abs_of_nonneg L.property]
    change ‖(L : ℝ)‖ * size w ≤ η
    calc
      _ = (L : ℝ)*size w := congrArg (· * size w) (Real.norm_of_nonneg L.property)
      _ ≤ η := (mul_le_mul_of_nonneg_left (hD a) L.property).trans ht
  have closeMultiplier {A : Type} (n W : ℕ) (P : (Fin d → ℤ) → Matrix (Fin n) (Fin n) ℂ)
      (u : A → TorusFun d (Fin n)) (v : ℕ → A → TorusFun d (Fin n))
      (hc : ∀ j, Close (fun a x => u a x j) (fun D a x => v D a x j)) (i : Fin n) :
      Close (fun a x => fourierMultiplier W P (u a) x i) (fun D a x => fourierMultiplier W P (v D a) x i) := by
    have hmul (f : TorusFun d (Fin n)) := polyL2 W _ (multiplierPoly n W P f) i
    refine ⟨fun a => hmul _, fun D a => hmul _, ?_⟩
    intro η hη
    let w := ∑ k ∈ freqBox d W, ∑ j, ‖P k i j‖
    let b := Real.sqrt ((T^d)⁻¹)
    let c := μ.real Set.univ ^ (2:ℝ)⁻¹
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hc' : 0 ≤ c := Real.rpow_nonneg ENNReal.toReal_nonneg _
    obtain ⟨τ,hτ,ht⟩ := scaleTolerance (w*b*c) η (by positivity) hη
    filter_upwards [Filter.eventually_all.2 (fun j => (hc j).2.2 τ hτ)] with D hD a
    have cf k (_ : k ∈ freqBox d W) j : ‖fourierCoeff (u a) k j-fourierCoeff (v D a) k j‖ ≤ b*τ :=
      (coeffL2 _ _ (fun t => (hc t).1 a) (fun t => (hc t).2.1 D a) k j).trans (mul_le_mul_of_nonneg_left (hD j a) hb)
    have hm x := multiplierStability n W P (u a) (v D a) (b*τ) cf x i
    apply (lpNorm_mono_real (memLp_const (w*(b*τ)) : MemLp (fun _ : Fin d → ℝ => w*(b*τ)) 2 μ) (fun x => hm x)).trans
    rw [lpNorm_const' (by norm_num) (by norm_num), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change w*(b*τ)*c ≤ η
    linarith only [ht, show w*(b*τ)*c = w*b*c*τ by ring]
  let smooth (D : ℕ) : FNO d ιa ιu := { Nhat with
    b := fun l => fourierProj D (Nhat.b l)
    b_memL2 := fun l => polyL2 D _ (projPoly D (Nhat.b l)) }
  have biasClose {A : Type} (l : Fin Nhat.depth) (i : Fin Nhat.lift) :
      Close (fun (_ : A) x => Nhat.b l x i) (fun D _ x => (smooth D).b l x i) := by
    refine ⟨fun _ => Nhat.b_memL2 l i,fun D _ => (smooth D).b_memL2 l i,?_⟩
    intro η hη
    have hvol := pow_pos hT d
    filter_upwards [biasSmoothing (η^2/T^d) (by positivity)] with D hD a
    have H := (inv_mul_lt_iff₀ hvol).mp (hD l i)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hvol.ne'] at H
    have hm := (Nhat.b_memL2 l i).sub ((smooth D).b_memL2 l i)
    apply (sq_le_sq₀ lpNorm_nonneg hη.le).mp
    rw [sizeSq _ hm]
    exact H.le
  let init (a : Inputs) : TorusFun d (Fin Nhat.lift) := fun x => Nhat.R.mulVec (a.val x)
  let state (ls : List (Fin Nhat.depth)) (a : Inputs) := ls.foldl (fun v l => Nhat.layer σ l v) (init a)
  let smState (D : ℕ) (ls : List (Fin Nhat.depth)) (a : Inputs) := ls.foldl (fun v l => (smooth D).layer σ l v) (init a)
  have closeFold (ls : List (Fin Nhat.depth)) (i : Fin Nhat.lift) :
      Close (fun a x => state ls a x i) (fun D a x => smState D ls a x i) := by
    induction ls using List.reverseRecOn generalizing i with
    | nil => exact closeMatrix Nhat.R (fun (a : Inputs) => a.val) (fun _ a => a.val) (fun j => closeSelf _ (fun a => a.property.1 j)) i
    | append_singleton ls l ih =>
      have hw := closeMatrix (Nhat.W l) (state ls) (fun D => smState D ls) ih i
      have hf := closeMultiplier Nhat.lift Nhat.modes (Nhat.P l) (state ls) (fun D => smState D ls) ih i
      simpa only [state, smState, List.foldl_append, List.foldl_cons, List.foldl_nil, FNO.layer, smooth, Pi.add_apply] using
        closeSigma (closeAdd (closeAdd hw (biasClose l i)) hf)
  let layers := List.finRange Nhat.depth
  have biasOut (i : ιu) : Close (fun (a : Inputs) x => Nhat.eval σ a.val x i)
      (fun D a x => (smooth D).eval σ a.val x i) := closeMatrix Nhat.Q _ _ (closeFold layers) i
  let sampled (D N : ℕ) (ls : List (Fin Nhat.depth)) (a : Inputs) :=
    interp N (ls.foldl (fun v l => (smooth D).layer σ l (interp N v)) (init a))
  have smoothClose (D : ℕ) (i : Fin Nhat.lift) :
      Close (fun a x => smState D layers a x i) (fun N a x => sampled D N layers a x i) := by
    refine ⟨fun a => (closeFold layers i).2.1 D a, fun N a => polyL2 N _ (interpPoly N _) i, ?_⟩
    intro η hη
    have hvol := pow_pos hT d
    obtain ⟨τ,hτ,ht⟩ := scaleTolerance (2*Real.sqrt (T^d)) η (by positivity) hη
    filter_upwards [smoothHidden (smooth D) D (fun l => projPoly D (Nhat.b l)) layers τ hτ] with N hN a
    have H := hN a i
    have hm : MemLp ((fun x => smState D layers a x i)-(fun x => sampled D N layers a x i)) 2 μ :=
      ((closeFold layers i).2.1 D a).sub (polyL2 N _ (interpPoly N _) i)
    apply (sq_le_sq₀ lpNorm_nonneg hη.le).mp
    rw [sizeSq _ hm]
    apply H.trans
    have hh := pow_le_pow_left₀ (by positivity) ht 2
    simpa only [mul_pow, Real.sq_sqrt hvol.le, show (2:ℝ)^2=4 by norm_num] using hh
  have discOut (D : ℕ) (i : ιu) : Close (fun (a : Inputs) x => (smooth D).eval σ a.val x i)
      (fun N a x => Nhat.Q.mulVec (sampled D N layers a x) i) :=
    closeMatrix Nhat.Q _ _ (smoothClose D) i
  have evalEq (D N : ℕ) (hN : 0 < N) (a : Inputs) :
      (⟨smooth D,N,hN⟩ : PsiFNO d ιa ιu).eval σ a.val = fun x => Nhat.Q.mulVec (sampled D N layers a x) := by
    have hf (ls : List (Fin Nhat.depth)) : ls.foldl (fun v l => interp N ((smooth D).layer σ l v))
        (interp N (init a)) = sampled D N ls a := by
      induction ls using List.reverseRecOn with
      | nil => rfl
      | append_singleton ls l ih => simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,sampled]
    exact congrArg (fun v : TorusFun d (Fin Nhat.lift) => fun x => Nhat.Q.mulVec (v x)) (hf layers)
  obtain ⟨r,hr,hsmall⟩ := scaleTolerance (Real.sqrt (Fintype.card ιu : ℝ)) ε (Real.sqrt_nonneg _) hε
  obtain ⟨D,hD⟩ := (Filter.eventually_all.2 (fun i => (biasOut i).2.2 (r/2) (half_pos hr))).exists
  obtain ⟨N,hN,hgrid⟩ := ((Filter.eventually_all.2 (fun i => (discOut D i).2.2 (r/2) (half_pos hr))).and
    (eventually_ge_atTop 1)).exists
  refine ⟨⟨smooth D,N,by omega⟩, fun a ha hc hb => ?_⟩
  let a' : Inputs := ⟨a, ha.1, hc, hb⟩
  rw [evalEq D N (by omega) a']
  let err : TorusFun d ιu := Nhat.eval σ a' - fun x => Nhat.Q.mulVec (sampled D N layers a' x)
  have hmerr : MemL2 err := fun i => ((biasOut i).1 a').sub ((discOut D i).2.1 N a')
  have bound (i : ιu) : size (fun x => err x i) ≤ r := by
    exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub ((biasOut i).1 a') ((biasOut i).2.1 D a') (by norm_num)).trans
      ((add_le_add (hD i a') (hN i a')).trans_eq (add_halves r))
  have total : (∑ i, (size (fun x => err x i))^2) ≤ ε^2 := by
    calc
      _ ≤ ∑ _i : ιu, r^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg (bound i) 2
      _ = (Real.sqrt (Fintype.card ιu : ℝ)*r)^2 := by simp [mul_pow,Real.sq_sqrt]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hsmall 2
  have sqInt (i : ιu) := (memLp_two_iff_integrable_sq (hmerr i).1).mp (hmerr i)
  have iden (i : ιu) : (∫⁻ x, ENNReal.ofReal ((err x i)^2) ∂μ) = ENNReal.ofReal ((size (fun x => err x i))^2) := by
    rw [sizeSq _ (hmerr i), ofReal_integral_eq_lintegral_ofReal (sqInt i) (ae_of_all _ fun _ => sq_nonneg _)]
  change (∫⁻ x, ∑ i, ENNReal.ofReal ((err x i)^2) ∂μ)^((1:ℝ)/2) ≤ ENNReal.ofReal ε
  rw [lintegral_finsetSum' (μ := μ) (f := fun i x => ENNReal.ofReal ((err x i)^2)) Finset.univ
    (fun i _ => ENNReal.measurable_ofReal.comp_aemeasurable (sqInt i).1.aemeasurable)]
  simp_rw [iden]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  calc
    _ ≤ (ENNReal.ofReal (ε^2))^((1:ℝ)/2) := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal total) (by positivity)
    _ = _ := by rw [ENNReal.ofReal_pow hε.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
where
  inputTools {d : ℕ} {ιa : Type} [Fintype ιa] (s B : ℝ) (hs : (d : ℝ)/2 < s) (hB : 0 < B)
      (charCont : ∀ k : Fin d → ℤ, Continuous (fourierChar k))
      (orth : ∀ k l : Fin d → ℤ, ((((2*Real.pi)^d)⁻¹ : ℝ) : ℂ) *
    (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) = if k = l then 1 else 0) :
      (∀ (k : Fin d → ℤ) (x), starRingEnd ℂ (fourierChar k x) = fourierChar (-k) x) ∧
      (∀ {ι : Type} (v : TorusFun d ι) (k) (i), starRingEnd ℂ (fourierCoeff v k i) = fourierCoeff v (-k) i) ∧
      (Tendsto (freqBox d) atTop atTop) ∧
      (∀ (δ : ℝ) (hδ : 0 < δ), ∀ᶠ N in atTop, ∀ a : TorusFun d ιa, MemL2 a → ContinuousOn a (torusBox d) →
        sobolevNorm s a ≤ ENNReal.ofReal B → ∀ x ∈ torusBox d, ∀ i,
          |a x i - fourierProj N a x i| ≤ δ) ∧
      (∃ R : ℝ, ∀ a : TorusFun d ιa, MemL2 a → ContinuousOn a (torusBox d) →
        sobolevNorm s a ≤ ENNReal.ofReal B → ∀ x ∈ torusBox d, ∀ i, |a x i| ≤ R) := by
    classical
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := by dsimp [T]; positivity
    have ortho : ∀ k l : Fin d → ℤ, (((T^d)⁻¹ : ℝ) : ℂ) *
    (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) = if k = l then 1 else 0 := orth
    let basis := PiLp.basisFun 2 ℝ (Fin d)
    let lattice := Submodule.span ℤ (Set.range basis)
    let ib := basis.restrictScalars ℤ
    let e : lattice ≃ₗ[ℤ] (Fin d → ℤ) := ib.equivFun
    have latticeRank : Module.finrank ℤ lattice = d := by
      rw [Module.finrank_eq_card_basis ib, Fintype.card_fin]
    have summableInversePower :
        Summable (fun k : Fin d → ℤ => (∑ j, (k j : ℝ)^2) ^ (-s)) := by
      apply e.toEquiv.summable_iff.mp
      have H := ZLattice.summable_norm_rpow lattice (-2*s) (by rw [latticeRank]; linarith)
      apply H.congr
      intro z
      have coord (j : Fin d) : ((e z j : ℤ) : ℝ) = (z.val j) :=
        basis.restrictScalars_repr_apply ℤ z j
      change ‖z‖ ^ (-2*s) = (∑ j, (e z j : ℝ)^2) ^ (-s)
      simp_rw [coord]
      rw [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe,
        ← Real.rpow_natCast_mul (norm_nonneg _)]
      norm_num
    have summableInverseWeight : Summable (fun k : Fin d → ℤ =>
        (1 + (∑ j, (k j : ℝ)^2) ^ s)⁻¹) := by
      apply Summable.of_norm_bounded_eventually summableInversePower
      filter_upwards [Filter.le_cofinite_iff_eventually_ne.mp
        (le_refl (Filter.cofinite : Filter (Fin d → ℤ))) 0] with k hk
      obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by simpa [funext_iff] using hk
      have hp : 0 < ∑ j, (k j : ℝ)^2 := Finset.sum_pos'
        (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hj)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hp.le]
      apply (inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hp s)).2
      linarith
    let weight (k : Fin d → ℤ) : ℝ := 1 + (∑ j, (k j : ℝ)^2)^s
    have weightPos (k) : 0 < weight k := by dsimp [weight]; positivity
    have finiteTail (η : ℝ) (hη : 0 < η) :
        ∃ S : Finset (Fin d → ℤ), ∀ U, Disjoint U S → ∀ c : (Fin d → ℤ) → ℂ,
          (∑ k ∈ U, ‖c k‖)^2 ≤ η * ∑ k ∈ U, weight k * ‖c k‖^2 := by
      obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp summableInverseWeight η hη
      refine ⟨S, ?_⟩
      intro U hU c
      have htail : ∑ k ∈ U, (weight k)⁻¹ ≤ η :=
        (le_abs_self _).trans (hS U hU).le
      have H := Finset.sum_mul_sq_le_sq_mul_sq U (fun k => (Real.sqrt (weight k))⁻¹)
        (fun k => Real.sqrt (weight k) * ‖c k‖)
      have hp (k) : Real.sqrt (weight k) ≠ 0 := (Real.sqrt_pos.2 (weightPos k)).ne'
      simp only [inv_mul_cancel_left₀ (hp _), inv_pow, mul_pow, Real.sq_sqrt (weightPos _).le] at H
      exact H.trans (mul_le_mul_of_nonneg_right htail (Finset.sum_nonneg fun k _ =>
        mul_nonneg (weightPos k).le (sq_nonneg _)))
    let V := T^d / 2
    have hV : 0 < V := by dsimp [V]; positivity
    have energyBound (a : TorusFun d ιa) (hb : sobolevNorm s a ≤ ENNReal.ofReal B)
        (i : ιa) (U : Finset (Fin d → ℤ)) :
        ∑ k ∈ U, weight k * ‖fourierCoeff a k i‖^2 ≤ B^2 / V := by
      apply (le_div_iff₀ hV).2
      rw [mul_comm, Finset.mul_sum]
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hV.le
        (mul_nonneg (weightPos k).le (sq_nonneg _))), ENNReal.ofReal_pow hB.le]
      refine le_trans ?_ (pow_le_pow_left' hb 2)
      have halfSquare (z : ENNReal) : (z ^ ((1 : ℝ)/2))^2 = z := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [sobolevNorm, halfSquare]
      refine le_trans (Finset.sum_le_sum ?_) (ENNReal.sum_le_tsum U)
      intro k _
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hV.le (weightPos k).le),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      exact mul_le_mul' le_rfl (Finset.single_le_sum (f := fun j => (‖fourierCoeff a k j‖₊ : ENNReal)^2)
        (fun _ _ => bot_le) (Finset.mem_univ i))
    have uniformTail (δ : ℝ) (hδ : 0 < δ) :
        ∃ S : Finset (Fin d → ℤ), ∀ U, Disjoint U S → ∀ a : TorusFun d ιa,
          sobolevNorm s a ≤ ENNReal.ofReal B → ∀ i,
            ∑ k ∈ U, ‖fourierCoeff a k i‖ < δ := by
      let C := B^2 / V
      have hC : 0 < C := by dsimp [C]; positivity
      let η := δ^2 / (2*C)
      have hη : 0 < η := by dsimp [η]; positivity
      obtain ⟨S, hS⟩ := finiteTail η hη
      refine ⟨S, fun U hU a hb i => ?_⟩
      have H := (hS U hU (fun k => fourierCoeff a k i)).trans
        (mul_le_mul_of_nonneg_left (energyBound a hb i U) hη.le)
      change _ ≤ η*C at H
      have he : η*C = δ^2/2 := by dsimp [η]; field_simp
      rw [he] at H
      by_contra! hn
      have hsq := pow_le_pow_left₀ hδ.le hn 2
      nlinarith [sq_pos_of_pos hδ]
    have absCoeffs (a : TorusFun d ιa) (hb : sobolevNorm s a ≤ ENNReal.ofReal B) (i : ιa) :
        Summable fun k => ‖fourierCoeff a k i‖ := by
      apply summable_iff_vanishing_norm.mpr
      intro δ hδ
      obtain ⟨S, hS⟩ := uniformTail δ hδ
      refine ⟨S, fun U hU => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact hS U hU a hb i
    have continuousSeries (a : TorusFun d ιa) (hb : sobolevNorm s a ≤ ENNReal.ofReal B) (i : ιa) :
        Continuous fun x => ∑' k, fourierCoeff a k i * fourierChar k x := by
      apply continuous_tsum (fun k => continuous_const.mul (charCont k)) (absCoeffs a hb i)
      intro k x
      simp [fourierChar, Complex.norm_exp_ofReal_mul_I]
    have seriesCoeff (c : (Fin d → ℤ) → ℂ) (hc : Summable fun k => ‖c k‖)
        (l : Fin d → ℤ) :
        (((T^d)⁻¹ : ℝ) : ℂ) * (∫ x in torusBox d,
          (∑' k, c k * fourierChar k x) * fourierChar (-l) x) = c l := by
      let f (k : Fin d → ℤ) (x : Fin d → ℝ) := c k * (fourierChar k x * fourierChar (-l) x)
      have hf (k) : Integrable (f k) (torusMeasure d) :=
        (continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc
      have hnorm (k x) : ‖f k x‖ = ‖c k‖ := by
        simp [f, norm_mul, fourierChar, Complex.norm_exp_ofReal_mul_I]
      have hsum : Summable fun k => ∫ x, ‖f k x‖ ∂torusMeasure d := by
        simp_rw [hnorm, integral_const, smul_eq_mul]
        exact hc.mul_left _
      have hx (x) : (∑' k, c k * fourierChar k x) * fourierChar (-l) x = ∑' k, f k x := by
        simp only [f, ← mul_assoc, tsum_mul_right]
      simp_rw [hx]
      rw [← integral_tsum_of_summable_integral_norm hf hsum, ← tsum_mul_left]
      have ht (k) : (((T^d)⁻¹ : ℝ) : ℂ) * (∫ x, f k x ∂torusMeasure d) =
          if k = l then c k else 0 := by
        simp only [f, integral_const_mul, mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (c k),
          ortho, mul_ite, mul_one, mul_zero]
      simp_rw [ht]
      simp
    have negChar (k : Fin d → ℤ) (x) :
        starRingEnd ℂ (fourierChar k x) = fourierChar (-k) x := by
      unfold fourierChar pairing
      rw [← Complex.exp_conj]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, map_mul, map_sum, map_intCast,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    Complex.ofReal_neg]
    have negCoeff {ι : Type} (v : TorusFun d ι) (k) (i) :
        starRingEnd ℂ (fourierCoeff v k i) = fourierCoeff v (-k) i := by
      unfold fourierCoeff
      rw [map_mul, ← integral_conj]
      simp only [Complex.conj_ofReal, map_mul, negChar]
    let series (a : TorusFun d ιa) : TorusFun d ιa := fun x i =>
      (∑' k, fourierCoeff a k i * fourierChar k x).re
    have seriesReal (a : TorusFun d ιa) (x) (i) :
        (series a x i : ℂ) = ∑' k, fourierCoeff a k i * fourierChar k x := by
      let z := ∑' k, fourierCoeff a k i * fourierChar k x
      have hz : starRingEnd ℂ z = z := by
        dsimp only [z]
        rw [RCLike.conj_tsum]
        simp only [map_mul, negCoeff, negChar]
        exact (Equiv.neg (Fin d → ℤ)).tsum_eq (fun k => fourierCoeff a k i * fourierChar k x)
      obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hz
      change (z.re : ℂ) = z
      simp [hr]
    have sameCoeff (a : TorusFun d ιa) (hb : sobolevNorm s a ≤ ENNReal.ofReal B) (l) (i) :
        fourierCoeff (series a) l i = fourierCoeff a l i := by
      unfold fourierCoeff at ⊢
      simp_rw [seriesReal]
      exact seriesCoeff _ (absCoeffs a hb i) l
    have seriesEqOn (a : TorusFun d ιa) (ha : MemL2 a) (hc : ContinuousOn a (torusBox d))
        (hb : sobolevNorm s a ≤ ENNReal.ofReal B) (i : ιa) :
        Set.EqOn (fun x => a x i) (fun x => series a x i) (torusBox d) := by
      letI : IsFiniteMeasure (torusMeasure d) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
      have hcont (j : ιa) : Continuous (fun x => series a x j) :=
        Complex.continuous_re.comp (continuousSeries a hb j)
      have hmS : MemL2 (series a) := fun j =>
        (memLp_two_iff_integrable_sq (hcont j).aestronglyMeasurable).2
          (((hcont j).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      have hmD : MemL2 (a - series a) := fun j => (ha j).sub (hmS j)
      have hint (v : TorusFun d ιa) (hv : MemL2 v) (k) :
          IntegrableOn (fun x => (v x i : ℂ) * fourierChar (-k) x) (torusBox d) :=
        ((hv i).integrable (by norm_num)).ofReal.mul_bdd (charCont (-k)).aestronglyMeasurable
          (c := 1) (ae_of_all _ fun x => by simp [fourierChar, Complex.norm_exp_ofReal_mul_I])
      have hz (k) : fourierCoeff (a - series a) k i = 0 := by
        calc
          _ = fourierCoeff a k i - fourierCoeff (series a) k i := by
            simp only [fourierCoeff, Pi.sub_apply, Complex.ofReal_sub, sub_mul]
            rw [integral_sub (hint a ha k) (hint _ hmS k), mul_sub]
          _ = 0 := by rw [sameCoeff a hb, sub_self]
      have HP := (AetherFourier.box_parseval (a - series a) hmD i).tsum_eq
      simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, tsum_zero] at HP
      have hzInt : (∫ x, ((a - series a) x i)^2 ∂torusMeasure d) = 0 :=
        (mul_eq_zero.mp HP.symm).resolve_left (inv_ne_zero (pow_ne_zero _ hT.ne'))
      have hAE := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ((a-series a) x i))
        ((memLp_two_iff_integrable_sq (hmD i).aestronglyMeasurable).mp (hmD i))).mp hzInt
      apply Measure.eqOn_of_ae_eq (μ := volume) _ ((continuous_apply i).comp_continuousOn hc)
        (hcont i).continuousOn
      · unfold torusBox
        rw [← Set.pi_univ_Icc, interior_pi_set Set.finite_univ, closure_pi_set]
        simp [closure_interior_Icc (ne_of_lt Real.two_pi_pos)]
      · filter_upwards [hAE] with x hx
        exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hx)
    have uniformPolynomialError (δ : ℝ) (hδ : 0 < δ) :
        ∃ S₀ : Finset (Fin d → ℤ), ∀ S, S₀ ⊆ S → ∀ a : TorusFun d ιa, MemL2 a →
          ContinuousOn a (torusBox d) → sobolevNorm s a ≤ ENNReal.ofReal B →
          ∀ x ∈ torusBox d, ∀ i,
            ‖(a x i : ℂ) - ∑ k ∈ S, fourierCoeff a k i * fourierChar k x‖ ≤ δ := by
      obtain ⟨S₀,hS⟩ := uniformTail δ hδ
      refine ⟨S₀, fun S hsub a ha hc hb x hx i => ?_⟩
      let f (k : Fin d → ℤ) := fourierCoeff a k i * fourierChar k x
      have hf (k) : ‖f k‖ = ‖fourierCoeff a k i‖ := by
        simp [f, fourierChar, norm_mul, Complex.norm_exp_ofReal_mul_I]
      have hsum : Summable f := .of_norm (by simpa only [hf] using absCoeffs a hb i)
      have he : a x i = series a x i := seriesEqOn a ha hc hb i hx
      rw [he, seriesReal]
      apply le_of_tendsto (hsum.hasSum.sub_const (∑ k ∈ S, f k) |>.norm)
      filter_upwards [eventually_ge_atTop S] with U hU
      change ‖(∑ k ∈ U, f k) - ∑ k ∈ S, f k‖ ≤ δ
      rw [← Finset.sum_sdiff hU, add_sub_cancel_right]
      exact (norm_sum_le _ _).trans (by simpa only [hf] using
        (hS (U \ S) (Finset.sdiff_disjoint.mono_right hsub) a hb i).le)
    have exhaustive : Tendsto (freqBox d) atTop atTop := by
      apply tendsto_atTop.2
      intro S
      let M := ∑ k ∈ S, ∑ j, (k j).natAbs
      filter_upwards [eventually_ge_atTop M] with N hN
      intro k hk
      simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      have h1 := Finset.single_le_sum (f := fun i => (k i).natAbs)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun q : Fin d → ℤ => ∑ i, (q i).natAbs)
        (fun q _ => Nat.zero_le _) hk
      have hj := h1.trans (h2.trans hN)
      omega
    have uniformProj (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ N in atTop, ∀ a : TorusFun d ιa, MemL2 a → ContinuousOn a (torusBox d) →
          sobolevNorm s a ≤ ENNReal.ofReal B → ∀ x ∈ torusBox d, ∀ i,
            |a x i - fourierProj N a x i| ≤ δ := by
      obtain ⟨S, hS⟩ := uniformPolynomialError δ hδ
      filter_upwards [(tendsto_atTop.1 exhaustive) S] with N hN
      intro a ha hc hb x hx i
      exact (Complex.abs_re_le_norm _).trans (hS _ hN a ha hc hb x hx i)
    refine ⟨negChar, @negCoeff, exhaustive, uniformProj, ?_⟩
    obtain ⟨N,hN⟩ := (uniformProj 1 zero_lt_one).exists
    let cap k := 1 + (B^2/V) / weight k
    refine ⟨1+∑ k ∈ freqBox d N, cap k, fun a ha hc hb x hx i => ?_⟩
    have hcap k : ‖fourierCoeff a k i‖ ≤ cap k := by
      have he := energyBound a hb i {k}
      rw [Finset.sum_singleton] at he
      have hsq := (le_div_iff₀' (weightPos k)).2 he
      dsimp [cap]
      nlinarith [sq_nonneg (‖fourierCoeff a k i‖-1)]
    have hproj : |fourierProj N a x i| ≤ ∑ k ∈ freqBox d N, cap k := by
      apply (Complex.abs_re_le_norm _).trans
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun k _ => by simpa only [norm_mul, fourierChar, Complex.norm_exp_ofReal_mul_I, mul_one] using hcap k
    have ht := abs_add_le (a x i-fourierProj N a x i) (fourierProj N a x i)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add (hN a ha hc hb x hx i) hproj)
  gridTools (d : ℕ) :
      (∀ (N : ℕ) (k t : Fin d → ℤ) (hk : k ∈ freqBox d N) (ht : t ∈ freqBox d N), ∑ j : Fin d → Fin (2*N+1), fourierChar k (gridPoint N j) *
          fourierChar (-t) (gridPoint N j) =
        if k = t then ((2*N+1 : ℕ) : ℂ)^d else 0) ∧
      (∀ (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v), interp N v = v) ∧
      (∀ (k l : Fin d → ℤ), ((((2*Real.pi)^d)⁻¹ : ℝ) : ℂ) *
      (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
        if k = l then 1 else 0) ∧
      (∀ (k : Fin d → ℤ), Continuous (fourierChar k)) ∧
      (∀ (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v)
      (i : ι) (l : Fin d → ℤ) (hl : l ∈ freqBox d N), fourierCoeff v l i = dft N v l i) ∧
      (∀ (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v) (i : ι), ((((2*Real.pi)^d)⁻¹ : ℝ) : ℂ) * (∫ x in torusBox d, (v x i : ℂ)^2) =
        ((((2*N+1 : ℝ)^d)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin d → Fin (2*N+1), (v (gridPoint N j) i : ℂ)^2) ∧
      (∀ (N : ℕ) {ι : Type} (v : TorusFun d ι) (j : Fin d → Fin (2*N+1)) (i : ι), interp N v (gridPoint N j) i = v (gridPoint N j) i) := by
    classical
    have gridOrth (q : ℕ) (hq : q ≠ 0) (k : ℤ) :
        let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / q)
        ∑ j : Fin q, (z ^ k) ^ (j : ℕ) =
          (if (q : ℤ) ∣ k then (q : ℂ) else 0) := by
      dsimp only
      let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / q)
      have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q hq
      change (∑ j : Fin q, (z ^ k) ^ (j : ℕ)) = _
      by_cases hk : (q : ℤ) ∣ k
      · simp [hk, (hz.zpow_eq_one_iff_dvd k).mpr hk]
      rw [if_neg hk, Fin.sum_univ_eq_sum_range (fun n => (z ^ k) ^ n)]
      have hn : z ^ k ≠ 1 := fun h => hk ((hz.zpow_eq_one_iff_dvd k).mp h)
      have hp : (z ^ k) ^ q = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hz.zpow_eq_one, one_zpow]
      exact (mul_eq_zero.mp ((geom_sum_mul (z ^ k) q).trans
        (by rw [hp, sub_self]))).resolve_right (sub_ne_zero.mpr hn)
    have gridChar (N : ℕ) (k : Fin d → ℤ) (j : Fin d → Fin (2*N+1)) :
        fourierChar k (gridPoint N j) =
          ∏ i, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2*N+1 : ℕ) : ℂ)) ^
            (k i)) ^ (j i : ℕ) := by
      unfold fourierChar pairing gridPoint
      push_cast
      rw [Finset.sum_mul, Complex.exp_sum]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
      congr 1
      ring
    have gridCharSum (N : ℕ) (k : Fin d → ℤ) :
        ∑ j : Fin d → Fin (2*N+1), fourierChar k (gridPoint N j) =
          ∏ i, (if ((2*N+1 : ℕ) : ℤ) ∣ k i then ((2*N+1 : ℕ) : ℂ) else 0) := by
      simp only [gridChar]
      rw [← Fintype.prod_sum (fun (i : Fin d) (j : Fin (2*N+1)) =>
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2*N+1 : ℕ) : ℂ)) ^ k i) ^ (j : ℕ))]
      apply Finset.prod_congr rfl
      intro i _
      exact gridOrth _ (by omega) _
    have gridGram (N : ℕ) (k t : Fin d → ℤ) (hk : k ∈ freqBox d N) (ht : t ∈ freqBox d N) :
        ∑ j : Fin d → Fin (2*N+1), fourierChar k (gridPoint N j) *
            fourierChar (-t) (gridPoint N j) =
          if k = t then ((2*N+1 : ℕ) : ℂ)^d else 0 := by
      have mulChar (x : Fin d → ℝ) :
          fourierChar k x * fourierChar (-t) x = fourierChar (k-t) x := by
        unfold fourierChar pairing
        rw [← Complex.exp_add, ← add_mul]
        congr 2
        push_cast
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp
        ring
      simp only [mulChar, gridCharSum]
      by_cases h : k = t
      · subst t
        simp
      rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, k i ≠ t i := by simpa [funext_iff] using h
      have hki := (Fintype.mem_piFinset.mp hk) i
      have hti := (Fintype.mem_piFinset.mp ht) i
      simp only [Finset.mem_Icc] at hki hti
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply if_neg
      intro hdiv
      have he := Int.eq_zero_of_abs_lt_dvd hdiv (by
        simp only [Pi.sub_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          abs_lt]
        omega)
      exact hi (sub_eq_zero.mp he)
    have discreteCoeff (N : ℕ) {ι : Type} (v : TorusFun d ι) (i : ι)
        (c : (Fin d → ℤ) → ℂ) (hc : ∀ x, (v x i : ℂ) = ∑ k ∈ freqBox d N, c k * fourierChar k x)
        (t : Fin d → ℤ) (ht : t ∈ freqBox d N) : dft N v t i = c t := by
        unfold dft
        simp_rw [hc, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun k hk => congrArg (c k * ·) (gridGram N k t hk ht))]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', ht, if_true]
        push_cast
        have hn : (2 * (N : ℂ) + 1) ≠ 0 := by
          exact_mod_cast (show 2*N+1 ≠ 0 by omega)
        field_simp [hn]
    have interpReproduces (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v) :
        interp N v = v := by
      funext x i
      obtain ⟨c, hc⟩ := hv i
      unfold interp
      rw [Finset.sum_congr rfl (fun k hk => by rw [discreteCoeff N v i c hc k hk]), ← hc]
      rfl
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := by dsimp [T]; positivity
    have intMode (l : ℤ) : (∫ x in Set.Icc (0 : ℝ) T,
        Complex.exp ((l : ℂ) * Complex.I * x)) = if l = 0 then (T : ℂ) else 0 := by
      rw [← setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le hT.le]
      by_cases hl : l = 0
      · simp [hl]
      · rw [if_neg hl, integral_exp_mul_complex (mul_ne_zero
            (by exact_mod_cast hl) Complex.I_ne_zero)]
        have hx : (l : ℂ) * Complex.I * (T : ℂ) = l * (2 * Real.pi * Complex.I) := by
          dsimp [T]; push_cast; ring
        simp [hx, Complex.exp_int_mul_two_pi_mul_I]
    have boxMeasure : torusMeasure d = Measure.pi (fun _ : Fin d =>
        (volume : Measure ℝ).restrict (Set.Icc 0 T)) := by
      change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict
        (Set.Icc (0 : Fin d → ℝ) (fun _ => T)) = _
      rw [← Set.pi_univ_Icc, Measure.restrict_pi_pi]
      rfl
    have intChar (k : Fin d → ℤ) : (∫ x in torusBox d, fourierChar k x) =
        if k = 0 then (T : ℂ)^d else 0 := by
      have hx (x : Fin d → ℝ) : fourierChar k x =
          ∏ j, Complex.exp ((k j : ℂ) * Complex.I * x j) := by
        unfold fourierChar pairing
        push_cast
        rw [Finset.sum_mul, Complex.exp_sum]
        congr 1
        funext j
        congr 1
        ring
      simp_rw [hx]
      change (∫ x, _ ∂torusMeasure d) = _
      rw [boxMeasure, MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun j (x : ℝ) => Complex.exp ((k j : ℂ) * Complex.I * x))]
      simp_rw [intMode]
      split_ifs with hk
      · simp [hk]
      · obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by simpa [funext_iff] using hk
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    have ortho (k l : Fin d → ℤ) : (((T^d)⁻¹ : ℝ) : ℂ) *
        (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
          if k = l then 1 else 0 := by
      have hx (x) : fourierChar k x * fourierChar (-l) x = fourierChar (k-l) x := by
        unfold fourierChar pairing
        rw [← Complex.exp_add, ← add_mul]
        congr 2
        push_cast
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp
        ring
      simp_rw [hx]
      rw [intChar]
      by_cases heq : k = l
      · simp [heq, hT.ne']
      · simp [heq, sub_ne_zero.mpr heq]
    have charCont (k : Fin d → ℤ) : Continuous (fourierChar k) := by
      unfold fourierChar pairing
      fun_prop
    have exactQuadrature (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v)
        (i : ι) (l : Fin d → ℤ) (hl : l ∈ freqBox d N) : fourierCoeff v l i = dft N v l i := by
      obtain ⟨c, hc⟩ := hv i
      rw [discreteCoeff N v i c hc l hl]
      unfold fourierCoeff
      simp_rw [hc, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
        rw [Finset.mul_sum]
        change (∑ k ∈ freqBox d N, (((T^d)⁻¹ : ℝ) : ℂ) * (c k * _)) = _
        simp_rw [mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (c _), ortho]
        simp [hl, mul_ite]
      · intro k _
        exact ((continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc)
    have gridEnergy (N : ℕ) {ι : Type} (v : TorusFun d ι) (hv : IsTrigPoly N v) (i : ι) :
        (((T^d)⁻¹ : ℝ) : ℂ) * (∫ x in torusBox d, (v x i : ℂ)^2) =
          ((((2*N+1 : ℝ)^d)⁻¹ : ℝ) : ℂ) *
            ∑ j : Fin d → Fin (2*N+1), (v (gridPoint N j) i : ℂ)^2 := by
      obtain ⟨c, hc⟩ := hv i
      have cv : Continuous (fun x => (v x i : ℂ)) := by
        simp_rw [hc]
        exact continuous_finsetSum _ fun k _ => continuous_const.mul (charCont k)
      have expand (x) : (v x i : ℂ)^2 =
          ∑ k ∈ freqBox d N, c k * ((v x i : ℂ) * fourierChar k x) := by
        calc
          _ = (v x i : ℂ) * (∑ k ∈ freqBox d N, c k * fourierChar k x) := by rw [← hc, sq]
          _ = _ := by simp only [Finset.mul_sum, mul_left_comm (v x i : ℂ)]
      simp_rw [expand]
      rw [integral_finsetSum]
      swap
      · intro k _
        exact (continuous_const.mul (cv.mul (charCont k))).continuousOn.integrableOn_compact isCompact_Icc
      rw [Finset.sum_comm (s := Finset.univ) (t := freqBox d N)]
      simp_rw [integral_const_mul, ← Finset.mul_sum]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hneg : -k ∈ freqBox d N := by
        simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hk ⊢
        intro j
        specialize hk j
        omega
      have he := exactQuadrature N v hv i (-k) hneg
      simp only [fourierCoeff, dft, neg_neg] at he
      simpa only [mul_left_comm (c k)] using congrArg (c k * ·) he
    have nodeInterp (N : ℕ) {ι : Type} (v : TorusFun d ι) (j : Fin d → Fin (2*N+1)) (i : ι) :
        interp N v (gridPoint N j) i = v (gridPoint N j) i := by
      let K := ↥(freqBox d N)
      let J := Fin d → Fin (2*N+1)
      let scale : ℂ := ((((2 * N + 1 : ℝ)^d)⁻¹ : ℝ) : ℂ)
      let analysisM : Matrix K J ℂ := fun k node => scale * fourierChar (-k.val) (gridPoint N node)
      let synth : Matrix J K ℂ := fun node k => fourierChar k.val (gridPoint N node)
      have cards : Fintype.card K = Fintype.card J := by
        have hc : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2*N+1 := by omega
        calc
          _ = (freqBox d N).card := Fintype.card_coe _
          _ = _ := by simp only [J, freqBox, Fintype.card_piFinset, Int.card_Icc, hc,
          Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have leftInv : analysisM * synth = 1 := by
        apply Matrix.ext
        intro k l
        change (∑ node : Fin d → Fin (2*N+1), (scale * fourierChar (-k.val) (gridPoint N node)) *
          fourierChar l.val (gridPoint N node)) = (1 : Matrix K K ℂ) k l
        simp only [mul_assoc, ← Finset.mul_sum]
        simp_rw [mul_comm (fourierChar (-k.val) _) (fourierChar l.val _)]
        rw [gridGram N _ _ l.property k.property]
        by_cases h : k = l
        · subst l
          simp [Matrix.one_apply, scale, show 2*(N : ℂ)+1 ≠ 0 by exact_mod_cast (show 2*N+1 ≠ 0 by omega)]
        · simp [Matrix.one_apply, h, show l.val ≠ k.val from fun he => h (Subtype.ext he.symm)]
      have rightInv := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq cards)).mp leftInv
      let samples : J → ℂ := fun node => (v (gridPoint N node) i : ℂ)
      have coeff (k : K) : analysisM.mulVec samples k = dft N v k.val i := by
        simp only [Matrix.mulVec, dotProduct, analysisM, samples, mul_assoc, ← Finset.mul_sum, dft, scale]
        congr 1
        apply Finset.sum_congr rfl
        intro node _
        exact mul_comm _ _
      have recov := congrFun (Matrix.mulVec_mulVec samples synth analysisM) j
      rw [rightInv, Matrix.one_mulVec] at recov
      change (∑ k : K, fourierChar k.val (gridPoint N j) * analysisM.mulVec samples k) = _ at recov
      simp_rw [coeff, mul_comm (fourierChar _ _) (dft _ _ _ _)] at recov
      exact congrArg Complex.re ((Finset.sum_coe_sort (freqBox d N)
        (fun k => dft N v k i * fourierChar k (gridPoint N j))).symm.trans recov)
    exact ⟨@gridGram, @interpReproduces, @ortho, @charCont, @exactQuadrature, @gridEnergy, @nodeInterp⟩
  polynomialClosure {d : ℕ} (N : ℕ) (q : Polynomial ℝ) :
      let Band (K : ℕ) (f : (Fin d → ℝ) → ℝ) := ∃ c : (Fin d → ℤ) → ℂ,
        ∀ x, (f x : ℂ) = ∑ k ∈ freqBox d K, c k * fourierChar k x
      ∃ M : ℕ, ∀ f, Band N f → Band M (fun x => q.eval (f x)) := by
    classical
    intro Band
    have boxMono {M N : ℕ} (h : M ≤ N) : freqBox d M ⊆ freqBox d N := by
      intro k hk
      simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
      intro j
      specialize hk j
      omega
    have regroup {α : Type} [Fintype α] (N : ℕ) (ks : α → Fin d → ℤ) (c : α → ℂ)
        (hks : ∀ j, ks j ∈ freqBox d N) (x) :
        ∑ j, c j * fourierChar (ks j) x = ∑ k ∈ freqBox d N,
          (∑ j, if ks j = k then c j else 0) * fourierChar k x := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm (s := freqBox d N)]
      simp [hks]
    have bandMono {M N : ℕ} {f} (h : M ≤ N) (hf : Band M f) : Band N f := by
      obtain ⟨c, hc⟩ := hf
      refine ⟨fun k => if k ∈ freqBox d M then c k else 0, fun x => ?_⟩
      rw [hc, ← Finset.sum_subset (boxMono h) (f := fun k => (if k ∈ freqBox d M then c k else 0) * fourierChar k x)
        (fun k _ hk => by simp [hk])]
      exact Finset.sum_congr rfl (fun k hk => by simp [hk])
    have bandConst (r : ℝ) : Band 0 (fun _ => r) := by
      refine ⟨fun k => if k = 0 then r else 0, fun x => ?_⟩
      have hz : (0 : Fin d → ℤ) ∈ freqBox d 0 := by
        simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, Nat.cast_zero, neg_zero, le_refl, and_self, implies_true]
      simp [ite_mul, hz, fourierChar, pairing]
    have bandAdd {M N : ℕ} {f g} (hf : Band M f) (hg : Band N g) : Band (max M N) (f+g) := by
      obtain ⟨c, hc⟩ := bandMono (le_max_left M N) hf
      obtain ⟨b, hb⟩ := bandMono (le_max_right M N) hg
      exact ⟨c+b, fun x => by simp only [Pi.add_apply, Complex.ofReal_add, hc, hb, add_mul,
        Finset.sum_add_distrib]⟩
    have charAdd (k t : Fin d → ℤ) (x) : fourierChar (k+t) x = fourierChar k x * fourierChar t x := by
      simp only [fourierChar, pairing, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
        Complex.ofReal_add, Complex.exp_add]
    have bandMul {M N : ℕ} {f g} (hf : Band M f) (hg : Band N g) : Band (M+N) (f*g) := by
      obtain ⟨c, hc⟩ := hf
      obtain ⟨b, hb⟩ := hg
      let J := ↥(freqBox d M) × ↥(freqBox d N)
      let ks (j : J) := j.1.val+j.2.val
      let cs (j : J) := c j.1.val*b j.2.val
      have hk (j : J) : ks j ∈ freqBox d (M+N) := by
        obtain ⟨⟨k,hk⟩,⟨t,ht⟩⟩ := j
        simp only [ks, freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply] at hk ht ⊢
        intro axis
        specialize hk axis; specialize ht axis; omega
      refine ⟨fun k => ∑ j, if ks j = k then cs j else 0, fun x => ?_⟩
      rw [← regroup _ ks cs hk, Pi.mul_apply, Complex.ofReal_mul, hc, hb]
      rw [← Finset.sum_coe_sort (freqBox d M), ← Finset.sum_coe_sort (freqBox d N)]
      simp only [J, Fintype.sum_prod_type, ks, cs, charAdd, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro t _
      ring
    have bandPolynomial (N : ℕ) (q : Polynomial ℝ) : ∃ M : ℕ, ∀ f, Band N f →
        Band M (fun x => q.eval (f x)) := by
      induction q using Polynomial.induction_on with
      | C r => exact ⟨0, fun f _ => by simpa only [Polynomial.eval_C] using bandConst r⟩
      | add p q hp hq =>
        obtain ⟨M,hm⟩ := hp
        obtain ⟨K,hk⟩ := hq
        exact ⟨_, fun f hf => by simpa only [Polynomial.eval_add, Pi.add_def] using bandAdd (hm f hf) (hk f hf)⟩
      | monomial n r ih =>
        obtain ⟨M,hm⟩ := ih
        refine ⟨M+N, fun f hf => ?_⟩
        simpa only [pow_succ, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X, Pi.mul_def] using bandMul (hm f hf) hf
    exact bandPolynomial N q

end FourierNeuralOperator
