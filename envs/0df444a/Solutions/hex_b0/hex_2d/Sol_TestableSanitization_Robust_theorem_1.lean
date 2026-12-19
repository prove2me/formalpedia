-- Prove2me | solution 1 for TestableSanitization.Robust.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:46:04.923435+00:00
-- url     : https://prove2.me/submissions/68a0bc7d-2d17-4dc7-967a-c5b3367c4d7e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_93.hex_d4.Thm_TestableSanitization_Robust_isolation_correction_programs
import Theorems.hex_c5.hex_90.Thm_TestableSanitization_Robust_lemma_12
import Theorems.hex_53.hex_b0.Thm_TestableSanitization_Robust_eq_5
import Theorems.hex_74.hex_d4.Thm_TestableSanitization_Robust_isolation_soundness
import Theorems.hex_9d.hex_8b.Thm_TestableSanitization_Robust_isolation_completeness
import Theorems.hex_48.hex_47.Thm_TestableSanitization_Robust_eq_8
open MeasureTheory
open TestableSanitization.Robust

theorem solution :
    ∃ (C : ℝ) (k : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ (d : ℕ) (α η ζ μ : ℝ), 1 ≤ d → 1 < α → 0 < η → η < 1 / 2 → 0 < ζ → ζ < 1 / 2 → 0 < μ →
        ∃ P E : Program, Admissible P ∧ Admissible E ∧ Deterministic E ∧
          IsTestableSanitizer d α η η ζ c μ P E ∧
          CostBounded d α η ζ μ
            (fun _ => C * (Real.log (1 / ζ) / η) + C)
            (fun _ => C * ((Real.log (1 / ζ) / η) * Real.log ((Real.log (1 / ζ) / η) / ζ) *
                (1 + 1 / (α ^ 2 - 1)) ^ d) + C)
            (fun r => C * ((d : ℝ) * ((Real.log (1 / ζ) / η) *
                Real.log ((Real.log (1 / ζ) / η) / ζ) * (1 + 1 / (α ^ 2 - 1)) ^ d) +
                (d : ℝ) ^ 2 * Real.log (1 + μ / r)) *
                Real.log (2 + d + 1 / η + 1 / ζ) ^ k + C)
            P := by


  classical
  obtain ⟨C,k,hC,h⟩ := isolation_correction_programs
  refine ⟨C * Real.exp 32,k,1/6,by positivity,by norm_num,by norm_num,?_⟩
  intro d α η ζ μ hd hα hη hη' hζ hζ' hμ
  obtain ⟨P,E,hP,hE,hdet,impl,cost⟩ := h d α η ζ μ hd hα hη hη' hζ hζ' hμ
  refine ⟨P,E,hP,hE,hdet,?_,?_⟩
  · intro r hr f hf D inst hD
    let L := α*r
    let b := bParam d L r
    let m := mParam (η/3) ζ
    let K := KParam b m ζ
    have hL : r < L := by unfold L; nlinarith
    have hL0 := hr.trans hL
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
    have hs : 0 < sParam d L r := by
      unfold sParam
      rw [sub_pos,Real.lt_sqrt (by positivity),div_pow,Real.sq_sqrt hd0.le,mul_pow]
      norm_num
      nlinarith
    have hs' : sParam d L r ≤ L := by
      unfold sParam
      rw [sub_le_iff_le_add,Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [add_sq,div_pow,Real.sq_sqrt hd0.le,mul_pow]
      simp only [div_eq_mul_inv]
      nlinarith [show 0 ≤ L*(4*r*(Real.sqrt d)⁻¹) by positivity]
    have hb : 0 < b := by unfold b bParam; positivity
    have hb' : b ≤ 1 := by
      unfold b bParam
      exact mul_le_one₀ (by norm_num) (by positivity)
        (pow_le_one₀ (by positivity) ((div_le_one hL0).mpr hs'))
    obtain ⟨F,N,hF,hN,ok⟩ := impl r hr f hf D hD
    have countMeas {Ω : Type} [MeasurableSpace Ω] (n : ℕ) (p : Ω → Fin n → Prop)
        [∀ w, DecidablePred (p w)] (hm' : ∀ i, MeasurableSet {w | p w i}) :
        Measurable (fun w => ((Finset.univ.filter (p w)).card : ℝ) / n) := by
      have he : (fun w => ((Finset.univ.filter (p w)).card : ℝ) / n) =
          fun w => (∑ i, {u | p u i}.indicator (fun _ => (1:ℝ)) w) / n := by
        funext w
        simp [Set.indicator,Finset.sum_boole]
      rw [he]
      exact (Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (hm' i))).div_const _
    have ms : Measurable (isoStat f L b m K) := by
      unfold isoStat
      apply countMeas
      intro i
      apply measurableSet_lt measurable_const
      unfold phiTilde
      apply countMeas
      intro j
      exact (measurableSet_eq_fun (hf.1.comp (by fun_prop)) (hf.1.comp (by fun_prop))).compl
    have transfer (A : Set (Streams d)) (T : Set ((Fin m → Pt d) × (Fin m → Fin K → Pt d)))
        (ht : MeasurableSet T) (hp : isoLaw D m K T ≤ ENNReal.ofReal (ζ/4))
        (ha : ∀ ω ∈ A, ω ∉ N → F ω ∈ T) : streamLaw D A ≤ ENNReal.ofReal ζ := by
      have hu : A ⊆ N ∪ F ⁻¹' T := fun ω hw => or_iff_not_imp_left.mpr (ha ω hw)
      refine (measure_mono hu).trans ((measure_union_le _ _).trans ?_)
      rw [hF.measure_preimage ht.nullMeasurableSet]
      refine (add_le_add hN hp).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    constructor
    · unfold Sound
      by_cases high : ENNReal.ofReal (3*(η/3)/2) < Iso D L f b
      · have hp := isolation_soundness d hd L b (η/3) ζ hL0 hb hb' (by positivity)
          (by linarith) hζ hζ' D f hf high
        apply transfer _ {w | isoStat f L b m K w ≤ η/3} (measurableSet_le ms measurable_const) hp
        rintro ω ⟨M,hacc,_⟩ hn
        exact (ok ω hn).1.mp ⟨M,hacc⟩
      refine (measure_mono (t := N) ?_).trans (hN.trans (ENNReal.ofReal_le_ofReal (by linarith)))
      rintro ω ⟨M,hacc,bad⟩
      by_contra hn
      obtain ⟨ht,H,hH,he⟩ := (ok ω hn).2 M hacc
      have hq := (eq_5 d hd r L (1/8) μ (η/2) hr hL (by norm_num) le_rfl hμ
        (by positivity) (by linarith) D hD f hf H hH (outputFn E d f M) he).1
      have htau : D {x | μ/(η/2) < ‖x‖} ≤ ENNReal.ofReal (η/2) := by
        have hm : Measurable (fun x : Pt d => ENNReal.ofReal ‖x‖) := by fun_prop
        refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hm.aemeasurable
          (ENNReal.ofReal_pos.mpr (show 0 < μ/(η/2) by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
        · exact fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)
        · apply le_trans (ENNReal.div_le_div_right hD _)
          rw [← ENNReal.ofReal_div_of_pos (by positivity),div_div_cancel₀ hμ.ne']
      have htot := hq.trans (add_le_add (le_of_not_gt high) htau)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show 3*(η/3)/2+η/2=η by ring,max_le_iff] at htot
      rcases bad with hbad|hbad|hbad
      · exact hbad ht
      · exact (not_lt_of_ge htot.2) (by simpa only [ne_comm] using hbad)
      · exact (not_lt_of_ge htot.1) hbad
    · intro hrob
      have h12 := (lemma_12 d hd D f hf L (b/4) hL0 (by positivity) (by linarith)).2
      have hsmall : Iso D L f (b/4) ≤ ENNReal.ofReal (η/3/2) := by
        rw [show η/3/2 = 1/6*η by ring]
        exact h12.1.trans (h12.2.trans hrob)
      have hp := isolation_completeness d hd L b (η/3) ζ hL0 hb hb' (by positivity)
        (by linarith) hζ hζ' D f hf (Or.inr hsmall)
      apply transfer _ {w | η/3 < isoStat f L b m K w} (measurableSet_lt measurable_const ms) hp
      intro ω hno hn
      exact lt_of_not_ge (fun hle => hno ((ok ω hn).1.mpr hle))
  · intro r hr f hf ω t
    obtain ⟨s,q,u⟩ := cost r hr f hf ω t
    let M := Real.log (1/ζ)/η
    let Q := M*Real.log (M/ζ)
    let T := (d:ℝ)^2*Real.log (1+μ/r)
    let G := Real.log (2+(d:ℝ)+1/η+1/ζ)^k
    let V := (α*r/sParam d (α*r) r)^d
    let W := (1+1/(α^2-1))^d
    have hm : 1 ≤ M := by
      have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2)
        (show 2 ≤ 1/ζ by rw [le_div_iff₀ hζ]; linarith)
      unfold M
      rw [le_div_iff₀ hη]
      linarith [Real.log_two_gt_d9]
    have hq : 0 ≤ Q := mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hζ];linarith))
    have ht : 0 ≤ T := mul_nonneg (sq_nonneg _) (Real.log_nonneg (by
      have : 0 < μ/r := by positivity
      linarith))
    have hg : 0 ≤ G := pow_nonneg (Real.log_nonneg (by
      have : 0 ≤ (d:ℝ)+1/η+1/ζ := by positivity
      linarith)) _
    have he : 1 ≤ Real.exp 32 := Real.one_le_exp_iff.mpr (by norm_num)
    have hc := le_mul_of_one_le_right hC.le he
    have hqv : Q*V ≤ Real.exp 32*(Q*W) := by
      exact (mul_le_mul_of_nonneg_left (eq_8 d hd α r hα hr) hq).trans_eq (mul_left_comm _ _ _)
    have htv : (d:ℝ)*(Q*V)+T ≤ Real.exp 32*((d:ℝ)*(Q*W)+T) := by
      rw [mul_add,mul_left_comm (Real.exp 32) (d:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left hqv (by positivity)) (le_mul_of_one_le_left ht he)
    refine ⟨s.trans (add_le_add (mul_le_mul_of_nonneg_right hc (show 0 ≤ M by linarith)) hc),
      q.trans (add_le_add ?_ hc),u.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hg) hc)⟩
    · exact (mul_le_mul_of_nonneg_left hqv hC.le).trans_eq (mul_assoc _ _ _).symm
    · exact (mul_le_mul_of_nonneg_left htv hC.le).trans_eq (mul_assoc _ _ _).symm
