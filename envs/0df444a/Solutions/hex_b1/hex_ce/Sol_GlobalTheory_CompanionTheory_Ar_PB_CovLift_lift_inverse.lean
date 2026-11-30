-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovLift.lift_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:04:54.971854+00:00
-- url     : https://prove2.me/submissions/76f3ddff-2a54-4020-9a7d-8b01089e5663

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Theorems.hex_20.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_isValueAt_orbit
import Theorems.hex_53.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_exists_value_family
import Theorems.hex_22.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_ne_zero_of_X_notMem
import Theorems.hex_08.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_basePart_orbit
import Theorems.hex_ce.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_comp_orbit
import Theorems.hex_15.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_exists_normalised
import Theorems.hex_26.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_good_open
import Theorems.hex_f5.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_val_inv
import Theorems.hex_e3.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_left_inv_val
import Theorems.hex_7e.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_minor_analytic
import Theorems.hex_d8.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_flag_transfer
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_symm
import Theorems.hex_bb.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_trans
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_eb.hex_cb.Thm_GlobalTheory_T_flag_cover_arithmetic_third
import Theorems.hex_20.hex_19.Thm_GlobalTheory_T_flag_model_base_projection_points
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovLift
namespace GlobalTheory.CompanionTheory.Ar.PB.CovLift
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 2) → IsArithVar (mCoordIdeal y') (d + 2) → ∀ z ∈ mcPts (mCoordIdeal y'), ∀ w₀ ∈ mcPts (mCoordIdeal y), CovMap.IsImg Cv z w₀ → ∀ (V : Set ((Σ k, baseIdx ι M.blk k) → ℂ)) (V' : Set ((Σ k, baseIdx ι' M'.blk k) → ℂ)) (s : ((Σ k, baseIdx ι M.blk k) → ℂ) → (Σ k, baseIdx ι' M'.blk k) → ℂ), IsOpen V → basePart M.blk w₀ ∈ V → IsOpen V' → basePart M'.blk z ∈ V' → AnalyticOnNhd ℂ s V → (∀ b'' ∈ V' ∩ mcPts (mCoordIdeal M'.x), ∀ w' ∈ V, SameOrbit w' (b'' ∘ Cv.v) → SameOrbit (s w') b'') → ∃ (U : Set ((Σ k, ι k) → ℂ)) (U' : Set ((Σ k, ι' k) → ℂ)) (f : ((Σ k, ι k) → ℂ) → (Σ k, ι' k) → ℂ), IsOpen U ∧ w₀ ∈ U ∧ IsOpen U' ∧ z ∈ U' ∧ AnalyticOnNhd ℂ f U ∧ ∀ z'' ∈ U' ∩ mcPts (mCoordIdeal y'), ∀ w ∈ U ∩ mcPts (mCoordIdeal y), CovMap.IsImg Cv z'' w → SameOrbit (f w) z'' := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M K' _ ι' _ Φ' _ y' M' Cv d hP hP' z hz w₀ hw₀ hImg V V' s hV hw₀V hV' hzV' hs hsO
  obtain ⟨P1, P2, P3⟩ := GlobalTheory.T.flag_model_base_projection_points K ι Φ y Ψ N j M
  obtain ⟨Q1, Q2, Q3⟩ := GlobalTheory.T.flag_model_base_projection_points K' ι' Φ' y' Ψ N j M'
  have hb := Q1 z hz
  have hwb₀ := P1 w₀ hw₀
  have hbase := GlobalTheory.T.flag_cover_arithmetic_third K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hP hP' z hz w₀ hImg
  obtain ⟨F', hF', hG'⟩ := Q2 _ hb
  obtain ⟨F, hF, hG⟩ := P2 _ hwb₀
  obtain ⟨W₁, hW₁o, hW₁m, hW₁s, hW₁g⟩ := good_open M F hwb₀ hG
  obtain ⟨W₂, hW₂o, hW₂m, hW₂s, hW₂g⟩ := good_open M' F' hb hG'
  have hbv : basePart M'.blk z ∘ Cv.v ∈ W₁ := hW₁s _ _ (Cj.sameOrbit_symm hbase) hW₁m
  obtain ⟨W₃, rT, hW₃o, hW₃m, hW₃s, hrTa, hrTv⟩ := exists_value_family hb
    (fun q : Ψ × Fin N × Fin N => ((F'.T q.1)⁻¹ * (F.T q.1).map Cv.φ) q.2.1 q.2.2)
    fun q => (Cv.agree _ hb F' F hF' hF hG' (hW₁g _ hbv) q.1 q.2.1 q.2.2).2
  obtain ⟨W₄, rU, hW₄o, hW₄m, hW₄s, hrUa, hrUv⟩ := exists_value_family hb
    (fun q : (Σ k, ι' k) × Finset (Fin N) => F'.u q.1 q.2) fun q => (hG'.2.1 q.1 q.2).1
  obtain ⟨W₅, rV, hW₅o, hW₅m, hW₅s, hrVa, hrVv⟩ := exists_value_family hwb₀
    (fun q : Finset (Fin N) × (Σ k, ι k) => F.u' q.1 q.2) fun q => (hG.2.1 q.2 q.1).2
  have hs₀ : SameOrbit (s (basePart M.blk w₀)) (basePart M'.blk z) := hsO _ ⟨hzV', hb⟩ _ hw₀V hbase
  have hbpc : Continuous (basePart M.blk : ((Σ k, ι k) → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ) :=
    continuous_pi fun q => continuous_apply _
  have hbpc' : Continuous (basePart M'.blk : ((Σ k, ι' k) → ℂ) → (Σ k, baseIdx ι' M'.blk k) → ℂ) :=
    continuous_pi fun q => continuous_apply _
  have hvc : Continuous fun t : (Σ k, baseIdx ι' M'.blk k) → ℂ => t ∘ Cv.v :=
    continuous_pi fun q => continuous_apply _
  have hbpa : ∀ w, AnalyticAt ℂ (basePart M.blk : ((Σ k, ι k) → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ) w := fun w =>
    analyticAt_pi_iff.2 fun q => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (Σ k, ι k) => ℂ) ⟨q.1.1, q.2⟩).analyticAt w
  let S : ((Σ k, ι k) → ℂ) → (Σ k, baseIdx ι' M'.blk k) → ℂ := fun w => s (basePart M.blk w)
  let U : Set ((Σ k, ι k) → ℂ) := basePart M.blk ⁻¹' ((V ∩ s ⁻¹' (W₃ ∩ W₄)) ∩ W₅)
  let U' : Set ((Σ k, ι' k) → ℂ) :=
    basePart M'.blk ⁻¹' ((V' ∩ W₂) ∩ (fun t => t ∘ Cv.v) ⁻¹' W₁)
  have hUo : IsOpen U := ((hs.continuousOn.isOpen_inter_preimage hV (hW₃o.inter hW₄o)).inter hW₅o).preimage hbpc
  have hU'o : IsOpen U' := ((hV'.inter hW₂o).inter (hW₁o.preimage hvc)).preimage hbpc'
  have hSa : ∀ w ∈ U, AnalyticAt ℂ S w := fun w hw => (hs _ hw.1.1).comp (hbpa w)
  let Tm : Ψ → ((Σ k, baseIdx ι' M'.blk k) → ℂ) → Matrix (Fin N) (Fin N) ℂ :=
    fun τ t => Matrix.of fun a b => rT (τ, a, b) t
  let G : ∀ (p : Ψ × Fin N) (k' : K') (k : K), ((Σ k, ι k) → ℂ) → ι' k' → ℂ := fun p k' k w m' =>
    ∑ I, rU (⟨k', m'⟩, I) (S w) * ∑ I', if IsStepRows N j p.2 I' then
      minorIJ (Tm p.1 (S w)) I I' * ∑ m : ι k, rV (I', ⟨k, m⟩) (basePart M.blk w) * w ⟨k, m⟩ else 0
  have core : ∀ z'' ∈ U' ∩ mcPts (mCoordIdeal y'), ∀ w ∈ U ∩ mcPts (mCoordIdeal y), CovMap.IsImg Cv z'' w →
      SameOrbit (S w) (basePart M'.blk z'') ∧ ∀ p k' k, M'.blk p = some k' → M.blk p = some k →
        ∃ c : ℂ, c ≠ 0 ∧ ∀ m', G p k' k w m' = c * z'' ⟨k', m'⟩ := by
    rintro z'' ⟨hzU, hzp⟩ w ⟨hwU, hwp⟩ hI
    have hb'' := Q1 z'' hzp
    have hg'' := hW₂g _ hzU.1.2
    obtain ⟨z₁, hz₁o, hz₁n⟩ := exists_normalised M' F' (z := z'') fun k => ne_zero_of_X_notMem (hg''.1 k)
    have hz₁ : z₁ ∈ mcPts (mCoordIdeal y') := mem_mcPts_of_sameOrbit hP'.2.1.2.1 hz₁o hzp
    have ho₁ := basePart_orbit M'.blk hz₁o
    have ht := Q1 z₁ hz₁
    have htW₂ := hW₂s _ _ ho₁ hzU.1.2
    have htv := hW₁s _ _ (comp_orbit Cv.block ho₁) hzU.2
    have hgt := hW₂g _ htW₂
    have hgv := hW₁g _ htv
    obtain ⟨h, hh⟩ := (Q3 F' hF' z₁ ht hgt hz₁n).1 hz₁
    obtain ⟨z₀, hz₀w, hz₀b, hz₀f⟩ := hI z₁ hz₁o F' F hF' hF hgt hgv h hh
    have hz₀ : z₀ ∈ mcPts (mCoordIdeal y) := mem_mcPts_of_sameOrbit hP.2.1.2.1 hz₀w hwp
    have hwb : SameOrbit (basePart M.blk w) (basePart M'.blk z'' ∘ Cv.v) :=
      Cj.sameOrbit_trans (basePart_orbit M.blk (Cj.sameOrbit_symm hz₀w))
        (Cj.sameOrbit_trans hz₀b (comp_orbit Cv.block ho₁))
    have hsw : SameOrbit (S w) (basePart M'.blk z'') := hsO _ ⟨hzU.1.1, hb''⟩ _ hwU.1.1 hwb
    refine ⟨hsw, fun p k' k hp' hp => ?_⟩
    have hb₀ := P1 z₀ hz₀
    have hb₀W := hW₁s _ _ hz₀b htv
    have hg₀ := hW₁g _ hb₀W
    obtain ⟨a', ha', e1⟩ := hh.2.2 p k' hp'
    obtain ⟨a, ha, e0⟩ := hz₀f.2.2 p k hp
    obtain ⟨c, hc, hcm⟩ := flag_transfer N j p.2 M.j_le
      (fun m I => valAt M.x (F.u ⟨k, m⟩ I) (basePart M.blk z₀))
      (fun I m => valAt M.x (F.u' I ⟨k, m⟩) (basePart M.blk z₀))
      (fun m I => valAt M'.x (F'.u ⟨k', m⟩ I) (basePart M'.blk z₁))
      (Matrix.of fun a b => valAt M'.x (((F'.T p.1)⁻¹ * (F.T p.1).map Cv.φ) a b) (basePart M'.blk z₁))
      (Cv.trans F' F (basePart M'.blk z₁) p.1) (h p.1) a a' (fun m => z₀ ⟨k, m⟩) (fun m => z₁ ⟨k', m⟩)
      (fun I I' hI hI' => left_inv_val M F hF hb₀ hg₀ p k hp I I' hI hI')
      (val_inv M M' Cv ht F' F hF' hF hgt hgv p.1) (hz₀f.2.1 p.1).1 ha ha' e0 e1
    have ht' : SameOrbit (basePart M'.blk z₁) (S w) := Cj.sameOrbit_trans ho₁ (Cj.sameOrbit_symm hsw)
    have hU : ∀ q, valAt M'.x (F'.u q.1 q.2) (basePart M'.blk z₁) = rU q (S w) := fun q =>
      valAt_eq ht (isValueAt_orbit (hrUv q _ hwU.1.2.2).1 ht')
    have hT : (Matrix.of fun a b => valAt M'.x (((F'.T p.1)⁻¹ * (F.T p.1).map Cv.φ) a b) (basePart M'.blk z₁)) =
        Tm p.1 (S w) := by
      ext a b
      exact valAt_eq ht (isValueAt_orbit (hrTv (p.1, a, b) _ hwU.1.2.1).1 ht')
    have hVv : ∀ I m, valAt M.x (F.u' I ⟨k, m⟩) (basePart M.blk z₀) = rV (I, ⟨k, m⟩) (basePart M.blk w) := fun I m =>
      valAt_eq hb₀ (isValueAt_orbit (hrVv (I, ⟨k, m⟩) _ hwU.2).1 (basePart_orbit M.blk hz₀w))
    obtain ⟨c₀, hc₀, e₀⟩ := hz₀w
    obtain ⟨c₁, hc₁, e₁⟩ := hz₁o
    have key : ∀ m', z₁ ⟨k', m'⟩ = c * c₀ k * G p k' k w m' := by
      intro m'
      rw [hcm m', mul_assoc]
      congr 1
      simp only [G]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      have h1 := hU (⟨k', m'⟩, I)
      simp only at h1
      rw [h1, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I' _ => ?_
      split_ifs
      · rw [hT, mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hVv, congrFun e₀ ⟨k, m⟩]
        ring
      · simp
    have hcc : c * c₀ k ≠ 0 := mul_ne_zero hc (hc₀ k)
    refine ⟨(c * c₀ k)⁻¹ * c₁ k', mul_ne_zero (inv_ne_zero hcc) (hc₁ k'), fun m' => ?_⟩
    have h1 := key m'
    rw [congrFun e₁ ⟨k', m'⟩] at h1
    rw [mul_assoc]
    exact (inv_mul_eq_iff_eq_mul₀ hcc).2 h1 |>.symm ▸ rfl
  have hw₀U : w₀ ∈ U := ⟨⟨hw₀V, hW₃s _ _ hs₀ hW₃m, hW₄s _ _ hs₀ hW₄m⟩, hW₅m⟩
  have hzU' : z ∈ U' := ⟨⟨hzV', hW₂m⟩, hbv⟩
  have hblk : ∀ k', ∃ fk : ((Σ k, ι k) → ℂ) → ι' k' → ℂ, (∀ m, ∀ w ∈ U, AnalyticAt ℂ (fun w => fk w m) w) ∧
      ∀ z'' ∈ U' ∩ mcPts (mCoordIdeal y'), ∀ w ∈ U ∩ mcPts (mCoordIdeal y), CovMap.IsImg Cv z'' w →
        ∃ c : ℂ, c ≠ 0 ∧ ∀ m, fk w m = c * z'' ⟨k', m⟩ := by
    intro k'
    by_cases h : ∃ p, M'.blk p = some k'
    · obtain ⟨p, hp'⟩ := h
      have hk : ∃ k, M.blk p = some k := by
        have h1 : M'.blk p ≠ none := by rw [hp']; simp
        have h2 : IsProperStep N j p.2 := by_contra fun e => h1 ((M'.blk_none p).2 e)
        exact Option.ne_none_iff_exists'.1 fun e => ((M.blk_none p).1 e) h2
      obtain ⟨k, hp⟩ := hk
      refine ⟨G p k' k, fun m w hw => ?_, fun z'' hz'' w hw hI => (core z'' hz'' w hw hI).2 p k' k hp' hp⟩
      have aU : ∀ q, AnalyticAt ℂ (fun w => rU q (S w)) w := fun q => (hrUa q (S w) hw.1.2.2).comp (hSa w hw)
      have aT : ∀ q, AnalyticAt ℂ (fun w => rT q (S w)) w := fun q => (hrTa q (S w) hw.1.2.1).comp (hSa w hw)
      have aV : ∀ q, AnalyticAt ℂ (fun w => rV q (basePart M.blk w)) w := fun q => (hrVa q _ hw.2).comp (hbpa w)
      have aw : ∀ q : Σ k, ι k, AnalyticAt ℂ (fun w : (Σ k, ι k) → ℂ => w q) w := fun q =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (Σ k, ι k) => ℂ) q).analyticAt w
      refine Finset.analyticAt_fun_sum _ fun I _ => (aU _).fun_mul (Finset.analyticAt_fun_sum _ fun I' _ => ?_)
      by_cases hst : IsStepRows N j p.2 I'
      · simp only [if_pos hst]
        exact (minor_analytic _ _ _ _ fun a b => aT _).fun_mul
          (Finset.analyticAt_fun_sum _ fun m _ => (aV _).fun_mul (aw _))
      · simp only [if_neg hst]
        exact analyticAt_const
    · have h' : ∀ p, M'.blk p ≠ some k' := fun p e => h ⟨p, e⟩
      refine ⟨fun w m => S w ⟨⟨k', h'⟩, m⟩, fun m w hw => analyticAt_pi_iff.1 (hSa w hw) ⟨⟨k', h'⟩, m⟩,
        fun z'' hz'' w hw hI => ?_⟩
      obtain ⟨c, hc, e⟩ := (core z'' hz'' w hw hI).1
      exact ⟨c ⟨k', h'⟩, hc _, fun m => congrFun e ⟨⟨k', h'⟩, m⟩⟩
  choose fk hfa hfc using hblk
  refine ⟨U, U', fun w q => fk q.1 w q.2, hUo, hw₀U, hU'o, hzU', fun w hw => ?_, ?_⟩
  · exact analyticAt_pi_iff.2 fun q => hfa q.1 q.2 w hw
  · intro z'' hz'' w hw hI
    choose c hc hm using fun k' => hfc k' z'' hz'' w hw hI
    exact ⟨c, hc, funext fun q => hm q.1 q.2⟩
end GlobalTheory.CompanionTheory.Ar.PB.CovLift
