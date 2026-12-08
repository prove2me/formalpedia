-- Prove2me | solution 1 for CausalFailureRank.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T16:36:57.010584+00:00
-- url     : https://prove2.me/submissions/7b71c260-bb10-4647-8b87-2e8f3e10aa6b

import Theorems.hex_2a.hex_0b.Thm_CausalFailureRank_eq_4
import Theorems.hex_f8.hex_8a.Thm_CausalFailureRank_lemma_B_3
import Theorems.hex_c1.hex_dc.Thm_CausalFailureRank_lower_bound
import Theorems.hex_ad.hex_48.Thm_CausalFailureRank_infinite_rank
import Theorems.hex_ff.hex_ff.Thm_CausalFailureRank_reference_cost
import Theorems.hex_66.hex_a9.Thm_CausalFailureRank_truncated_controller
import Definitions.hex_80.hex_2c.Def_CausalFailureRank_coefficient
import Definitions.hex_df.hex_bf.Def_CausalFailureRank_V
import Definitions.hex_1f.hex_96.Def_CausalFailureRank_Qualifies
import Definitions.hex_8c.hex_15.Def_CausalFailureRank_G
import Definitions.hex_3b.hex_53.Def_CausalFailureRank_refController
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

section

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace MainPricePK
variable {N q : ℕ}

noncomputable def mainDetPolicy (I : Instance N q)
    (π : History I → Action N q) : Policy I where
  Ω := PUnit
  ν := Measure.dirac PUnit.unit
  act _ h := π h
  measurable_act _ _ := MeasurableSet.const _

theorem main_det_failure (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) :
    failProb I κ caps (mainDetPolicy I π) =
      tapeLaw I {ω | ¬ SuccessFrom I κ caps π (initState I) ω} := by
  let e : Sample I ≃ᵐ PUnit × Sample I := (MeasurableEquiv.punitProd (α := Sample I)).symm
  change ((Measure.dirac PUnit.unit).prod (tapeLaw I)) {x : PUnit × Sample I |
    ¬ SuccessFrom I κ caps π (initState I) x.2} = _
  rw [Measure.dirac_prod]
  change ((tapeLaw I).map e) _ = _
  rw [e.measurableEmbedding.map_apply] <;> rfl

theorem main_det_bill (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) :
    expBill I κ caps (mainDetPolicy I π) =
      ∫⁻ ω, billFrom I κ caps π (initState I) ω ∂(tapeLaw I) := by
  let e : Sample I ≃ᵐ PUnit × Sample I := (MeasurableEquiv.punitProd (α := Sample I)).symm
  change (∫⁻ x : PUnit × Sample I, billFrom I κ caps π (initState I) x.2
    ∂((Measure.dirac PUnit.unit).prod (tapeLaw I))) = _
  rw [Measure.dirac_prod]
  change (∫⁻ x : PUnit × Sample I, billFrom I κ caps π (initState I) x.2 ∂((tapeLaw I).map e)) = _
  rw [lintegral_map_equiv] <;> rfl

theorem main_value_lower (I : Instance N q) (κ : Contract) (caps : Caps N)
    (δ : ℝ) (hδ : 0 < δ) :
    ENNReal.ofReal (G I 0 Finset.univ (1/δ)-1) ≤ V I κ caps δ := by
  exact le_iInf fun p => le_iInf fun h => lower_bound I κ caps p δ hδ h

theorem main_value_det_le (I : Instance N q) (κ : Contract) (caps : Caps N)
    (δ : ℝ) (π : History I → Action N q)
    (hs : tapeLaw I {ω | ¬ SuccessFrom I κ caps π (initState I) ω} ≤ ENNReal.ofReal δ) :
    V I κ caps δ ≤ ∫⁻ ω, billFrom I κ caps π (initState I) ω ∂(tapeLaw I) := by
  rw [← main_det_bill I κ caps π]
  apply (iInf_le _ (mainDetPolicy I π)).trans
  apply iInf_le
  rwa [main_det_failure]

noncomputable def mainSelection (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) :
    Option (Fin q) :=
  if h : ∃ j ∈ I.S i ∩ R, rank I (i.val+1) (R.erase j) = db I i R
  then some h.choose else none

theorem mainSelection_valid (I : Instance N q) : IsBadChildSelection I (mainSelection I) := by
  intro i R h
  obtain ⟨j,hj,hE⟩ := Finset.exists_mem_eq_sup (I.S i ∩ R) h
    (fun t => rank I (i.val+1) (R.erase t))
  have E : ∃ j ∈ I.S i ∩ R, rank I (i.val+1) (R.erase j) = db I i R := ⟨j,hj,hE.symm⟩
  refine ⟨E.choose,?_,E.choose_spec⟩
  unfold mainSelection
  rw [dif_pos E]

noncomputable def mainScale (I : Instance N q) (d : ℕ) (δ : ℝ) : ℝ :=
  C I 0 Finset.univ * iterLog d (1/δ)

theorem main_qualifies_upper (I : Instance N q) (d : ℕ) (hr : rank I 0 Finset.univ = d)
    (η : ℝ) (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ : ℝ, 0 < δ → δ/2 < r₀ → δ ≤ 1/2 →
      ∀ caps : Caps N, Qualifies I caps δ →
        V I .currentPay caps δ ≤
          ENNReal.ofReal ((1+η)*mainScale I d (δ/2)) +
          ENNReal.ofReal ((min N q : ℕ) * fmax I) := by
  let sel := mainSelection I
  have hs : IsBadChildSelection I sel := mainSelection_valid I
  obtain ⟨r₀,h₀,H⟩ := (reference_cost I sel hs 0 (Nat.zero_le _) Finset.univ).1 d hr η hη
  refine ⟨r₀,h₀,?_⟩
  intro δ hδ hδr hδ' caps hqual
  obtain ⟨Mbar,Lbar,hML,hQ,hH⟩ := hqual
  obtain ⟨hRisk,hBill,_⟩ := truncated_controller I sel hs caps δ hδ hδ' Mbar Lbar hML hQ hH
  let obs := fun ω => obsBillFrom I .currentPay (noCaps N)
    (refAction I sel none 0 Finset.univ (δ/2)) (initState I) ω
  let c := ENNReal.ofReal ((min N q : ℕ) * fmax I)
  have hc : ∀ ω, billFrom I .currentPay (noCaps N)
      (refAction I sel none 0 Finset.univ (δ/2)) (initState I) ω ≤ obs ω + c :=
    (reference_cost I sel hs 0 (Nat.zero_le _) Finset.univ).2.2 (δ/2) (by positivity) (by linarith)
  have hb : (∫⁻ ω, obs ω ∂(tapeLaw I)) ≤ ENNReal.ofReal ((1+η)*mainScale I d (δ/2)) := by
    simpa only [obs,mainScale,mul_assoc,entryState,initState] using H (δ/2) (by positivity) hδr (by linarith)
  calc
    _ ≤ ∫⁻ ω, billFrom I .currentPay caps (refAction I sel (some (Qhat I δ Mbar Lbar))
            0 Finset.univ (δ/2)) (initState I) ω ∂(tapeLaw I) := main_value_det_le I .currentPay caps δ _ hRisk
    _ ≤ ∫⁻ ω, obs ω + c ∂(tapeLaw I) := lintegral_mono fun ω => (hBill ω).trans (hc ω)
    _ = (∫⁻ ω, obs ω ∂(tapeLaw I)) + c := by rw [lintegral_add_right obs measurable_const] <;> simp
    _ ≤ _ := add_le_add_left hb c

theorem main_contract_le (I : Instance N q) (caps : Caps N) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hc : Qualifies I caps δ) :
    V I .current caps δ ≤ V I .currentPay caps δ := by
  obtain ⟨M,L,hML,hQ,hH⟩ := hc
  exact (truncated_controller I (mainSelection I) (mainSelection_valid I) caps δ hδ hδ' M L hML hQ hH).2.2

end MainPricePK
end CausalFailureRank
end

section

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace MainPricePK
variable {N q : ℕ}

theorem iterLog_next (d : ℕ) (t : ℝ) : iterLog (d+1) t = Real.log (iterLog d t) := by
  simp [iterLog,Function.iterate_succ_apply']

theorem iterLog_atTop (d : ℕ) : Tendsto (iterLog d) atTop atTop := by
  induction d with
  | zero => exact tendsto_id
  | succ d ih =>
    change Tendsto (fun t => iterLog (d+1) t) atTop atTop
    simp_rw [iterLog_next]
    exact Real.tendsto_log_atTop.comp ih

theorem iterLog_eventually_pos (d : ℕ) : ∀ᶠ t : ℝ in atTop, 0 < iterLog d t :=
  (iterLog_atTop d).eventually_gt_atTop 0

def Scaled (f : ℝ → ℝ) (d : ℕ) (a : ℝ) : Prop :=
  Tendsto (fun t => f t/iterLog d t) atTop (𝓝 a)

theorem scaled_self (d : ℕ) : Scaled (iterLog d) d 1 := by
  apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact (div_self hp.ne').symm

theorem scaled_identity : Scaled (fun t => t) 0 1 := scaled_self 0

theorem scaled_tends_atTop {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (ha : 0 < a) :
    Tendsto f atTop atTop := by
  have E : Tendsto (fun t => (f t/iterLog d t)*iterLog d t) atTop atTop :=
    H.pos_mul_atTop ha (iterLog_atTop d)
  apply E.congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact div_mul_cancel₀ _ hp.ne'

theorem scaled_log {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (ha : 0 < a) :
    Scaled (fun t => Real.log (f t)) (d+1) 1 := by
  have P := (scaled_tends_atTop H ha).eventually_gt_atTop 0
  have M : Tendsto (fun t => Real.log (f t/iterLog d t)) atTop (𝓝 (Real.log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp H
  have Z := M.div_atTop (iterLog_atTop (d+1))
  have C := (scaled_self (d+1)).add Z
  rw [add_zero] at C
  apply C.congr'
  filter_upwards [P,iterLog_eventually_pos d,iterLog_eventually_pos (d+1)] with t hf hd hs
  rw [Real.log_div hf.ne' hd.ne']
  change iterLog (d+1) t/iterLog (d+1) t +
      (Real.log (f t)-Real.log (iterLog d t))/iterLog (d+1) t =
      Real.log (f t)/iterLog (d+1) t
  rw [← add_div,iterLog_next]
  ring
theorem ref_scaled_mul {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (c : ℝ) :
    Scaled (fun t => c * f t) d (c*a) := by
  simpa only [Scaled,mul_div_assoc] using H.const_mul c

theorem ref_scaled_at_dilation (c : ℝ) (hc : 0 < c) (d : ℕ) :
    Scaled (fun t => iterLog d (c*t)) d (if d=0 then c else 1) := by
  induction d with
  | zero =>
    simpa [iterLog] using ref_scaled_mul scaled_identity c
  | succ d ih =>
    have hpos : 0 < (if d=0 then c else (1:ℝ)) := by split <;> positivity
    simpa only [Nat.succ_ne_zero,if_false, ← iterLog_next] using scaled_log ih hpos

theorem main_finite_rank_pos (I : Instance N q) (d : ℕ)
    (hr : rank I 0 Finset.univ = d) : 0 < d := by
  by_contra hn
  have E : d = 0 := by omega
  subst d
  have hC := ((lemma_B_3 I 0 Finset.univ).2 0 hr).1
  have H := (eq_4 I).1 Finset.univ 0 hr
  have K (i : Fin N) : db I i Finset.univ + 1 ≠ (0 : ℕ∞) := by
    have H' : (1:ℕ∞) ≤ db I i Finset.univ + 1 := by simpa using add_le_add_right (show (0:ℕ∞) ≤ db I i Finset.univ from bot_le) 1
    exact fun h => (by decide : ¬ (1 : ℕ∞) ≤ 0) (h ▸ H')
  simp [K] at H
  linarith

theorem main_reciprocal_top :
    Tendsto (fun δ : ℝ => 1/δ) (𝓝[>] (0:ℝ)) atTop := by
  simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

theorem main_scale_top (I : Instance N q) (d : ℕ) (hC : 0 < C I 0 Finset.univ) :
    Tendsto (mainScale I d) (𝓝[>] (0:ℝ)) atTop := by
  exact ((iterLog_atTop d).comp main_reciprocal_top).const_mul_atTop hC

theorem main_scale_half_ratio (I : Instance N q) (d : ℕ)
    (hd : 0 < d) (hC : 0 < C I 0 Finset.univ) :
    Tendsto (fun δ : ℝ => mainScale I d (δ/2) / mainScale I d δ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have H := ref_scaled_at_dilation 2 (by norm_num) d
  rw [if_neg hd.ne'] at H
  apply (H.comp main_reciprocal_top).congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hp : 0 < δ := hδ
  change iterLog d (2*(1/δ))/iterLog d (1/δ) =
    (C I 0 Finset.univ * iterLog d (1/(δ/2)))/(C I 0 Finset.univ * iterLog d (1/δ))
  rw [show 1/(δ/2) = 2*(1/δ) by field_simp, mul_div_mul_left _ _ hC.ne']

theorem main_eventual_lower (I : Instance N q) (d : ℕ) (hR : rank I 0 Finset.univ = d)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ caps : Caps N,
      ENNReal.ofReal ((1-ε)*mainScale I d δ) ≤ V I .current caps δ := by
  obtain ⟨hC,hG⟩ := (lemma_B_3 I 0 Finset.univ).2 d hR
  have H₁ : Tendsto (fun δ => G I 0 Finset.univ (1/δ) / mainScale I d δ)
      (𝓝[>] (0:ℝ)) (𝓝 1) := hG.comp main_reciprocal_top
  have HT := main_scale_top I d hC
  have H₂ := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] 0) (𝓝 1)).div_atTop HT
  have L : Tendsto (fun δ => (G I 0 Finset.univ (1/δ)-1) / mainScale I d δ)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by simpa only [sub_div,sub_zero] using H₁.sub H₂
  filter_upwards [(tendsto_order.mp L).1 (1-ε) (by linarith),HT.eventually_gt_atTop 0,
    self_mem_nhdsWithin] with δ hδ hS hd
  intro caps
  have H := (lt_div_iff₀ hS).mp hδ
  exact (ENNReal.ofReal_le_ofReal H.le).trans (main_value_lower I .current caps δ hd)

theorem main_eventual_upper (I : Instance N q) (d : ℕ) (hR : rank I 0 Finset.univ = d)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ caps : Caps N, Qualifies I caps δ →
      V I .currentPay caps δ ≤ ENNReal.ofReal ((1+ε)*mainScale I d δ) := by
  have hC := ((lemma_B_3 I 0 Finset.univ).2 d hR).1
  have hdp := main_finite_rank_pos I d hR
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨r₀,hr₀,H⟩ := main_qualifies_upper I d hR η hη
  let F : ℝ := max ((min N q : ℕ) * fmax I) 0
  have hF : 0 ≤ F := le_max_right _ _
  have SA := main_scale_top I d hC
  have T₁ := (main_scale_half_ratio I d hdp hC).const_mul (1+η)
  have T₂ := (tendsto_const_nhds : Tendsto (fun _ : ℝ => F) (𝓝[>] 0) (𝓝 F)).div_atTop SA
  have L : Tendsto (fun δ => ((1+η)*mainScale I d (δ/2)+F) / mainScale I d δ)
      (𝓝[>] (0:ℝ)) (𝓝 (1+η)) := by
    simpa only [add_div,mul_div_assoc,mul_one,add_zero] using T₁.add T₂
  have hsmall : 0 < min (2*r₀) (1/2) := lt_min (by positivity) (by norm_num)
  have hSratio := (tendsto_order.mp (main_scale_half_ratio I d hdp hC)).1 0 (by norm_num)
  filter_upwards [(tendsto_order.mp L).2 (1+ε) (by dsimp [η]; linarith),
    Ioo_mem_nhdsGT hsmall, SA.eventually_gt_atTop 0,hSratio] with δ hδ hs hP hp
  have hs' : δ ∈ Set.Ioo (0:ℝ) (min (2*r₀) (1/2)) := hs
  have h0 : 0 < δ := hs'.1
  have hq : δ ≤ 1/2 := hs'.2.le.trans (min_le_right _ _)
  have hlt : δ/2 < r₀ := by linarith [hs'.2.trans_le (min_le_left (2*r₀) (1/2))]
  have hn : 0 ≤ (1+η)*mainScale I d (δ/2) :=
    mul_nonneg (by positivity) ((div_pos_iff_of_pos_right hP).mp hp).le
  intro caps hqual
  calc
    _ ≤ ENNReal.ofReal ((1+η)*mainScale I d (δ/2)) + ENNReal.ofReal ((min N q : ℕ) * fmax I) :=
      H δ h0 hlt hq caps hqual
    _ ≤ ENNReal.ofReal ((1+η)*mainScale I d (δ/2)) + ENNReal.ofReal F :=
      add_le_add_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
    _ = ENNReal.ofReal ((1+η)*mainScale I d (δ/2)+F) := (ENNReal.ofReal_add hn hF).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hP).mp hδ).le

theorem main_value_ratio (I : Instance N q) (d : ℕ) (hR : rank I 0 Finset.univ = d)
    (κ : Contract) (caps : ℝ → Caps N) (hqual : ∀ᶠ δ in 𝓝[>] (0:ℝ), Qualifies I (caps δ) δ) :
    Tendsto (fun δ => (V I κ (caps δ) δ).toReal / mainScale I d δ) (𝓝[>] 0) (𝓝 1) := by
  have hC := ((lemma_B_3 I 0 Finset.univ).2 d hR).1
  have HT := main_scale_top I d hC
  have hContract : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      V I .current (caps δ) δ ≤ V I κ (caps δ) δ ∧
        V I κ (caps δ) δ ≤ V I .currentPay (caps δ) δ := by
    filter_upwards [hqual,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with δ hc hδ
    have HL := main_contract_le I (caps δ) δ hδ.1 hδ.2.le hc
    cases κ
    · exact ⟨le_rfl,HL⟩
    · exact ⟨HL,le_rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let ε := (1-l)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [main_eventual_lower I d hR ε hε,main_eventual_upper I d hR 1 (by norm_num),
      hContract,hqual, HT.eventually_gt_atTop 0] with δ L U hc hq hs
    have hFin : V I κ (caps δ) δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hc.2.trans (U (caps δ) hq))
    have L' := ENNReal.toReal_mono hFin ((L (caps δ)).trans hc.1)
    rw [ENNReal.toReal_ofReal'] at L'
    apply (lt_div_iff₀ hs).mpr
    have H : l < 1-ε := by dsimp [ε]; linarith
    exact (mul_lt_mul_of_pos_right H hs).trans_le ((le_max_left _ _).trans L')
  · intro u hu
    let ε := (u-1)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [main_eventual_upper I d hR ε hε,hContract,hqual,HT.eventually_gt_atTop 0] with δ U hc hq hs
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc.2.trans (U (caps δ) hq))
    rw [ENNReal.toReal_ofReal (by positivity)] at H
    apply (div_lt_iff₀ hs).mpr
    have H' : 1+ε < u := by dsimp [ε]; linarith
    exact H.trans_lt (mul_lt_mul_of_pos_right H' hs)

end MainPricePK
end CausalFailureRank
end

section

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace MainPricePK

variable {N q : ℕ}

open scoped Classical in
/-- **Theorem 3.1 (Fixed-graph price law).** Zang, Li, Jin, Xu, *Causal Failure Rank Determines Statistical Depth*, preprint (STOC 2027 submission, version of 2026-11-03, sha256 721c8b0d…), §3.1, p.6: "Under early reports and contract I, with
the freshness, correction, and charging rules of Section 2, suppose the given sampling and call limits
satisfy the explicit sufficient bounds in Section B.5. If d = ρ(1, U) < ∞, the infimum V_I(δ) of expected
actual observation and correction charges satisfies V_I(δ) = C(1, U) ℓ_d(1/δ)(1 + o(1)), C(1, U) > 0.
(3) For any fixed initial remaining set R of finite rank d, its coefficient has the ordered expression
C(1, R) = Σ_{i=1}^N A_i 1{b_i = d − 1}, … (4) If the initial rank is infinite, zero observations suffice
and the actual correction bill remains bounded. The asymptotic statement is pointwise for each fixed
graph and channel instance. The lower bound holds regardless of those resource bounds."

**Formalization Note.** Pointwise: the threshold in `∀ᶠ δ` follows the instance and `ε`, and is uniform
over caps, since "the given sampling and call limits may vary" as `δ → 0`; the last conjunct of the first
clause is (3) literally, for every family of caps. The lower bound is on the larger class (`current`, delayed
execution) and for all caps, including none; the upper bound is on the smaller class (`currentPay`). Stage
`1` is `0`. `V` is valued in `ℝ≥0∞`, and `toReal` is taken only under the certificate, where it is finite. -/
theorem theorem_3_1 (I : Instance N q) :
    (∀ d : ℕ, rank I 0 Finset.univ = d →
      0 < C I 0 Finset.univ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ caps : Caps N,
        ENNReal.ofReal ((1 - ε) * C I 0 Finset.univ * iterLog d (1 / δ)) ≤ V I .current caps δ) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ caps : Caps N, Qualifies I caps δ →
        V I .currentPay caps δ ≤ ENNReal.ofReal ((1 + ε) * C I 0 Finset.univ * iterLog d (1 / δ))) ∧
      ∀ (κ : Contract) (caps : ℝ → Caps N), (∀ᶠ δ in 𝓝[>] (0 : ℝ), Qualifies I (caps δ) δ) →
        Tendsto (fun δ => (V I κ (caps δ) δ).toReal / (C I 0 Finset.univ * iterLog d (1 / δ)))
          (𝓝[>] 0) (𝓝 1)) ∧
    (∀ (R : Finset (Fin q)) (d : ℕ), rank I 0 R = d →
      C I 0 R = ∑ i : Fin N, if db I i R + 1 = d then A I i else 0) ∧
    (rank I 0 Finset.univ = ⊤ → ∀ caps : Caps N,
      ((∑ i, I.normalCalls i + min N q : ℕ) : ℕ∞) ≤ caps.H →
      ∃ π : History I → Action N q, ∀ ω,
        (∀ n, (runFrom I .currentPay caps π (initState I) ω n).history.countP Event.isObs = 0) ∧
        SuccessFrom I .currentPay caps π (initState I) ω ∧
        billFrom I .currentPay caps π (initState I) ω ≤ ENNReal.ofReal ((min N q : ℕ) * fmax I)) := by
  refine ⟨?_,(eq_4 I).1,fun h caps hH => infinite_rank I h caps hH⟩
  intro d hR
  refine ⟨((lemma_B_3 I 0 Finset.univ).2 d hR).1,?_,?_,?_⟩
  · intro ε hε
    filter_upwards [main_eventual_lower I d hR ε hε] with δ h caps
    simpa only [mainScale,mul_assoc] using h caps
  · intro ε hε
    filter_upwards [main_eventual_upper I d hR ε hε] with δ h caps hq
    simpa only [mainScale,mul_assoc] using h caps hq
  · exact main_value_ratio I d hR

end MainPricePK
end CausalFailureRank

end

section
open MeasureTheory Filter Topology Set CausalFailureRank
open scoped ENNReal Classical
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) :
    (∀ d : ℕ, rank I 0 Finset.univ = d →
      0 < C I 0 Finset.univ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ caps : Caps N,
        ENNReal.ofReal ((1 - ε) * C I 0 Finset.univ * iterLog d (1 / δ)) ≤ V I .current caps δ) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ caps : Caps N, Qualifies I caps δ →
        V I .currentPay caps δ ≤ ENNReal.ofReal ((1 + ε) * C I 0 Finset.univ * iterLog d (1 / δ))) ∧
      ∀ (κ : Contract) (caps : ℝ → Caps N), (∀ᶠ δ in 𝓝[>] (0 : ℝ), Qualifies I (caps δ) δ) →
        Tendsto (fun δ => (V I κ (caps δ) δ).toReal / (C I 0 Finset.univ * iterLog d (1 / δ)))
          (𝓝[>] 0) (𝓝 1)) ∧
    (∀ (R : Finset (Fin q)) (d : ℕ), rank I 0 R = d →
      C I 0 R = ∑ i : Fin N, if db I i R + 1 = d then A I i else 0) ∧
    (rank I 0 Finset.univ = ⊤ → ∀ caps : Caps N,
      ((∑ i, I.normalCalls i + min N q : ℕ) : ℕ∞) ≤ caps.H →
      ∃ π : History I → Action N q, ∀ ω,
        (∀ n, (runFrom I .currentPay caps π (initState I) ω n).history.countP Event.isObs = 0) ∧
        SuccessFrom I .currentPay caps π (initState I) ω ∧
        billFrom I .currentPay caps π (initState I) ω ≤ ENNReal.ofReal ((min N q : ℕ) * fmax I)) := by
  exact CausalFailureRank.MainPricePK.theorem_3_1 I
end
