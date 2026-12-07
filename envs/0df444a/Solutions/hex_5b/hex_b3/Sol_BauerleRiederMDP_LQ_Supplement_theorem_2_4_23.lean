-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_2_4_23
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:01:50.007992+00:00
-- url     : https://prove2.me/submissions/327a6c83-2ba3-48ec-b38e-dc5bacb5e0b4

import Mathlib
import Definitions.hex_1f.hex_99.Def_MDPFinance_Bellman_Model
import Definitions.hex_d2.hex_cd.Def_MDPFinance_Bellman_Policy
import Definitions.hex_f9.hex_2e.Def_MDPFinance_Bellman_Operators
import Definitions.hex_be.hex_25.Def_MDPFinance_Bellman_History
import Definitions.hex_80.hex_06.Def_BauerleRiederMDP_FiniteHorizon_Policy
import Definitions.hex_42.hex_c5.Def_BauerleRiederMDP_FiniteHorizon_stepKernel
import Definitions.hex_2d.hex_0a.Def_BauerleRiederMDP_FiniteHorizon_pathKernel
import Definitions.hex_fe.hex_65.Def_BauerleRiederMDP_FiniteHorizon_pathReward
import Definitions.hex_4a.hex_e6.Def_BauerleRiederMDP_FiniteHorizon_markovRule
import Definitions.hex_1d.hex_2d.Def_BauerleRiederMDP_FiniteHorizon_Vpi
import Definitions.hex_1b.hex_2d.Def_BauerleRiederMDP_FiniteHorizon_V
import Definitions.hex_06.hex_af.Def_BauerleRiederMDP_FiniteHorizon_deltaN
import Definitions.hex_3b.hex_eb.Def_BauerleRiederMDP_FiniteHorizon_IntegrabilityAssumption
import Definitions.hex_90.hex_1d.Def_BauerleRiederMDP_FiniteHorizon_IsOptimal
import Definitions.hex_b2.hex_85.Def_BauerleRiederMDP_FiniteHorizon_TWellDefined
import Definitions.hex_43.hex_65.Def_BauerleRiederMDP_FiniteHorizon_StructureAssumption
import Definitions.hex_29.hex_f3.Def_BauerleRiederMDP_FiniteHorizon_IsUpperBoundingFunction
import Definitions.hex_f9.hex_b5.Def_MDPFinance_Contracting_Model
import Definitions.hex_a2.hex_07.Def_MDPFinance_Contracting_Bounding
import Definitions.hex_b3.hex_f3.Def_BauerleRiederMDP_ConvexModels_ConvexOnVia
import Definitions.hex_ce.hex_42.Def_BauerleRiederMDP_ConvexModels_ConcaveOnVia
import Definitions.hex_13.hex_5b.Def_BauerleRiederMDP_LQ_Supplement_KernelOrderLE

open MeasureTheory ProbabilityTheory
open MDPFinance.Bellman (MarkovDecisionModel)
open MDPFinance.Contracting (IBbPlus)
open BauerleRiederMDP.FiniteHorizon
open BauerleRiederMDP.ConvexModels (ConvexOnVia ConcaveOnVia)

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 2.4.23** (Bäuerle & Rieder, *Markov Decision Processes with Applications to Finance*
(2011), Theorem 2.4.23, p.38, PDF 53). Suppose a Markov Decision Model with upper bounding function
`b` is given which satisfies the Structure Assumption (SA_N) with the set `IM^⋄_n` where
`⋄ ∈ {st, cv, cx}` (`IM_st`, `IM_cv`, `IM_cx` are the increasing, concave, convex functions in
`IB_b^+`). If for all `n = 0, 1, …, N − 1`: `Q_n(·|x, a) ≤_⋄ Q̃_n(·|x, a)` for all `(x, a) ∈ D_n`, then
`V_n ≤ Ṽ_n` for `n = 0, 1, …, N − 1`, where `Ṽ_n` are the value functions of the model with
transition kernels `Q̃_n`.

**Formalization Note.** `E ⊂ ℝ^d` and `A ⊂ ℝ^m` are Borel sets with the componentwise order
(§2.4.4, p.35), as subtypes of `Fin d → ℝ`, `Fin m → ℝ`; `E` is not a vector space, and convexity and
concavity are the published `ConvexOnVia`, `ConcaveOnVia` along the inclusion. The class `P` is
one of the three; the order `≤_⋄` is `KernelOrderLE P` (expectations of the class's functions,
whenever they exist; the functions of `IM^⋄` may take `−∞`). The model with `Q̃` is `Mt`: it has
the same `D_n`, `r_n`, `g_N` and carries only the standing assumption (A_N); (SA_N) and `b` are
assumed for the original model only. The printed "`(x, a) ∈ D`" is `D_n`. Both `V_n` and `Ṽ_n`
are suprema of path-law values over Markov policies. -/
theorem solution {d m N : ℕ} {SE : Set (Fin d → ℝ)} {SA : Set (Fin m → ℝ)}
    (hSE : MeasurableSet SE) (hSA : MeasurableSet SA)
    (M Mt : MarkovDecisionModel SE SA N) (b : SE → ℝ) (hb : IsUpperBoundingFunction M b)
    (P : (SE → EReal) → Prop)
    (hP : P = Monotone ∨ P = ConcaveOnVia Subtype.val Set.univ ∨
      P = ConvexOnVia Subtype.val Set.univ)
    (Deltas : ℕ → Set (SE → SA))
    (hSAN : StructureAssumption M (fun _ => {v | v ∈ IBbPlus b ∧ P v}) Deltas)
    (hANt : IntegrabilityAssumption Mt)
    (hD : ∀ n < N, Mt.D n = M.D n)
    (hr : ∀ n < N, ∀ xa ∈ M.D n, Mt.r n xa = M.r n xa)
    (hg : ∀ x, Mt.g x = M.g x)
    (hQ : ∀ n < N, ∀ xa ∈ M.D n, KernelOrderLE P (M.Q n xa) (Mt.Q n xa)) :
    ∀ n < N, ∀ x, V M n x ≤ V Mt n x := by
      have stepL : ∀ {E A : Type} [MeasurableSpace E] [MeasurableSpace A] {N : ℕ}
          (M' : MarkovDecisionModel E A N) (m j : ℕ) (f : MDPFinance.Bellman.Hist E A j → A) (hf : Measurable f)
          (hm : m < N) (G : MDPFinance.Bellman.Hist E A (j+1) → ENNReal) (hG : Measurable G) (h : MDPFinance.Bellman.Hist E A j),
          ∫⁻ p, G p ∂(stepKernel M' m j f hf h) =
            ∫⁻ x', G (h, f h, x') ∂(M'.Q m (MDPFinance.Bellman.histState j h, f h)) := by
        intro E A _ _ N M' m j f hf hm G hG h
        have : IsMarkovKernel (M'.Q m) := ⟨fun xa => M'.hQ_prob m hm xa⟩
        have hφ : Measurable (fun p : MDPFinance.Bellman.Hist E A j × E => ((p.1, f p.1, p.2) : MDPFinance.Bellman.Hist E A j × A × E)) :=
          measurable_fst.prodMk ((hf.comp measurable_fst).prodMk measurable_snd)
        have h1 := Kernel.lintegral_map (Kernel.id ×ₖ (M'.Q m).comap (fun h => (MDPFinance.Bellman.histState j h, f h))
          ((MDPFinance.Bellman.measurable_histState j).prodMk hf)) hφ h (g' := G) hG
        have h2 := Kernel.lintegral_id_prod (hG.comp hφ) ((M'.Q m).comap (fun h => (MDPFinance.Bellman.histState j h, f h))
          ((MDPFinance.Bellman.measurable_histState j).prodMk hf)) h
        rw [Kernel.comap_apply] at h2
        exact h1.trans h2
      have supz : ∀ x : EReal, (x ⊔ 0).toENNReal = x.toENNReal := by
        intro x
        rcases le_total x 0 with h | h
        · rw [sup_of_le_right h, EReal.toENNReal_of_nonpos h, EReal.toENNReal_zero]
        · rw [sup_of_le_left h]
      have fin_eq : ∀ a b : ENNReal, a ≠ ⊤ → b ≠ ⊤ →
          (a : EReal) + -(b : EReal) = ((a.toReal - b.toReal : ℝ) : EReal) := by
        intro a b ha hb
        rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb]
        norm_cast
      -- Lemma C
      have lemC : ∀ A B X Y : ENNReal, A + Y = B + X → X ≤ A → Y ≤ B →
          (A : EReal) + -(B : EReal) ≤ (X : EReal) + -(Y : EReal) ∧
          (A ≠ ⊤ → (A : EReal) + -(B : EReal) = (X : EReal) + -(Y : EReal)) := by
        intro A B X Y hs hXA hYB
        by_cases hB : B = ⊤
        · subst hB
          have hlhs : (A : EReal) + -((⊤ : ENNReal) : EReal) = ⊥ := by simp
          refine ⟨by rw [hlhs]; exact bot_le, fun hA => ?_⟩
          have hY : Y = ⊤ := by
            by_contra hY
            rw [top_add] at hs
            exact ENNReal.add_ne_top.mpr ⟨hA, hY⟩ hs
          subst hY; rw [hlhs]; simp
        · have hY : Y ≠ ⊤ := ne_top_of_le_ne_top hB hYB
          by_cases hA : A = ⊤
          · subst hA
            have hX : X = ⊤ := by
              by_contra hX
              rw [top_add] at hs
              exact ENNReal.add_ne_top.mpr ⟨hB, hX⟩ hs.symm
            subst hX
            refine ⟨?_, fun h => absurd rfl h⟩
            have : ((⊤ : ENNReal) : EReal) + -(Y : EReal) = ⊤ := by
              rw [← EReal.coe_ennreal_toReal hY]; simp
            rw [this]; exact le_top
          · have hX : X ≠ ⊤ := ne_top_of_le_ne_top hA hXA
            have : A.toReal - B.toReal = X.toReal - Y.toReal := by
              have := congrArg ENNReal.toReal hs
              rw [ENNReal.toReal_add hA hY, ENNReal.toReal_add hB hX] at this
              linarith
            rw [fin_eq _ _ hA hB, fin_eq _ _ hX hY, this]
            exact ⟨le_rfl, fun _ => rfl⟩
      -- Lemma D
      have lemD : ∀ a b : ENNReal,
          a + ((-((a : EReal) + -(b : EReal))) ⊔ 0).toENNReal
            = b + (((a : EReal) + -(b : EReal)) ⊔ 0).toENNReal ∧
          (((a : EReal) + -(b : EReal)) ⊔ 0).toENNReal ≤ a ∧
          ((-((a : EReal) + -(b : EReal))) ⊔ 0).toENNReal ≤ b := by
        intro a b
        rw [supz, supz]
        by_cases hb : b = ⊤
        · subst hb; simp
        by_cases ha : a = ⊤
        · subst ha
          have : ((⊤ : ENNReal) : EReal) + -(b : EReal) = ⊤ := by
            rw [← EReal.coe_ennreal_toReal hb]; simp
          rw [this]; simp
        rw [fin_eq _ _ ha hb, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
        rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
        have h1 := ENNReal.toReal_nonneg (a := a)
        have h2 := ENNReal.toReal_nonneg (a := b)
        simp only [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
        rcases le_total a.toReal b.toReal with h | h
        · rw [ENNReal.ofReal_of_nonpos (by linarith : a.toReal - b.toReal ≤ 0), add_zero,
            ← ENNReal.ofReal_add h1 (by linarith)]
          refine ⟨by congr 1; ring, by simp, ENNReal.ofReal_le_ofReal (by linarith)⟩
        · rw [ENNReal.ofReal_of_nonpos (by linarith : -(a.toReal - b.toReal) ≤ 0), add_zero,
            ← ENNReal.ofReal_add h2 (by linarith)]
          refine ⟨by congr 1; ring, ENNReal.ofReal_le_ofReal (by linarith), by simp⟩
      -- Lemma E
      have lemE : ∀ (c : ℝ) (Pv Nv Pu Nu : ENNReal),
          Pv + Nu + ENNReal.ofReal (-c) = Nv + Pu + ENNReal.ofReal c →
          Pv ≤ Pu + ENNReal.ofReal c → Pu ≤ Pv + ENNReal.ofReal (-c) →
          Nv ≤ Nu + ENNReal.ofReal (-c) → Nu ≤ Nv + ENNReal.ofReal c →
          (Pv : EReal) + -(Nv : EReal) = (c : EReal) + ((Pu : EReal) + -(Nu : EReal)) := by
        intro c Pv Nv Pu Nu hs h1 h2 h3 h4
        by_cases hNu : Nu = ⊤
        · have hNv : Nv = ⊤ := by
            by_contra hNv; rw [hNu] at h4
            exact (ENNReal.add_ne_top.mpr ⟨hNv, ENNReal.ofReal_ne_top⟩) (top_le_iff.mp h4)
          subst hNu hNv; simp
        have hNv : Nv ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hNu, ENNReal.ofReal_ne_top⟩) h3
        by_cases hPu : Pu = ⊤
        · have hPv : Pv = ⊤ := by
            by_contra hPv; rw [hPu] at h2
            exact (ENNReal.add_ne_top.mpr ⟨hPv, ENNReal.ofReal_ne_top⟩) (top_le_iff.mp h2)
          subst hPu hPv
          rw [← EReal.coe_ennreal_toReal hNu, ← EReal.coe_ennreal_toReal hNv]; simp
        have hPv : Pv ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hPu, ENNReal.ofReal_ne_top⟩) h1
        rw [fin_eq _ _ hPv hNv, fin_eq _ _ hPu hNu]
        have := congrArg ENNReal.toReal hs
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hPv, hNu⟩) ENNReal.ofReal_ne_top,
          ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hNv, hPu⟩) ENNReal.ofReal_ne_top,
          ENNReal.toReal_add hPv hNu, ENNReal.toReal_add hNv hPu, ENNReal.toReal_ofReal',
          ENNReal.toReal_ofReal'] at this
        rw [← EReal.coe_add]; congr 1
        rcases le_total c 0 with hc | hc
        · rw [max_eq_left (by linarith : 0 ≤ -c), max_eq_right hc] at this; linarith
        · rw [max_eq_right (by linarith : -c ≤ 0), max_eq_left hc] at this; linarith
      have lemF : ∀ (c : ℝ) (t : EReal),
          ((((c : EReal) + t) ⊔ 0).toENNReal + ((-t) ⊔ 0).toENNReal + ENNReal.ofReal (-c)
            = ((-((c : EReal) + t)) ⊔ 0).toENNReal + (t ⊔ 0).toENNReal + ENNReal.ofReal c) ∧
          (((c : EReal) + t) ⊔ 0).toENNReal ≤ (t ⊔ 0).toENNReal + ENNReal.ofReal c ∧
          (t ⊔ 0).toENNReal ≤ (((c : EReal) + t) ⊔ 0).toENNReal + ENNReal.ofReal (-c) ∧
          ((-((c : EReal) + t)) ⊔ 0).toENNReal ≤ ((-t) ⊔ 0).toENNReal + ENNReal.ofReal (-c) ∧
          ((-t) ⊔ 0).toENNReal ≤ ((-((c : EReal) + t)) ⊔ 0).toENNReal + ENNReal.ofReal c := by
        intro c t
        simp only [supz]
        induction t using EReal.rec with
        | bot => simp
        | top => simp
        | coe s =>
          rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg]
          simp only [EReal.real_coe_toENNReal]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp [ENNReal.add_eq_top])]
            simp only [ENNReal.toReal_add, ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true,
              ENNReal.add_ne_top, and_self, ENNReal.toReal_ofReal']
            simp only [max_def]; split_ifs <;> linarith
          · exact ENNReal.ofReal_add_le.trans (le_of_eq (add_comm _ _))
          · calc ENNReal.ofReal s = ENNReal.ofReal ((c + s) + -c) := by ring_nf
              _ ≤ _ := ENNReal.ofReal_add_le
          · calc ENNReal.ofReal (-(c + s)) = ENNReal.ofReal (-s + -c) := by ring_nf
              _ ≤ _ := ENNReal.ofReal_add_le
          · calc ENNReal.ofReal (-s) = ENNReal.ofReal (-(c+s) + c) := by ring_nf
              _ ≤ _ := ENNReal.ofReal_add_le
      have mp : ∀ {X : Type} [MeasurableSpace X] (w : X → EReal), Measurable w →
          Measurable (fun y => (w y ⊔ 0).toENNReal) :=
        fun w hw => (hw.max measurable_const).ereal_toENNReal
      have mn : ∀ {X : Type} [MeasurableSpace X] (w : X → EReal), Measurable w →
          Measurable (fun y => ((-w y) ⊔ 0).toENNReal) :=
        fun w hw => (hw.neg.max measurable_const).ereal_toENNReal
      have lemA : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X), IsProbabilityMeasure μ →
          ∀ (c : ℝ) (u : X → EReal), Measurable u →
          MDPFinance.Bellman.erealIntegral μ (fun y => (c : EReal) + u y)
            = c + MDPFinance.Bellman.erealIntegral μ u := by
        intro X _ μ hμ c u hu
        unfold MDPFinance.Bellman.erealIntegral
        have hv : Measurable (fun y => (c : EReal) + u y) := measurable_const.add hu
        apply lemE c
        · have key := lintegral_congr (μ := μ) (fun y => (lemF c (u y)).1)
          rw [lintegral_add_right _ measurable_const, lintegral_add_left (mp _ hv),
            lintegral_add_right _ measurable_const, lintegral_add_left (mn _ hv),
            lintegral_const, lintegral_const, measure_univ, mul_one, mul_one] at key
          exact key
        · calc _ ≤ ∫⁻ y, ((u y ⊔ 0).toENNReal + ENNReal.ofReal c) ∂μ :=
                lintegral_mono (fun y => (lemF c (u y)).2.1)
            _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        · calc _ ≤ ∫⁻ y, ((((c : EReal) + u y) ⊔ 0).toENNReal + ENNReal.ofReal (-c)) ∂μ :=
                lintegral_mono (fun y => (lemF c (u y)).2.2.1)
            _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        · calc _ ≤ ∫⁻ y, (((-u y) ⊔ 0).toENNReal + ENNReal.ofReal (-c)) ∂μ :=
                lintegral_mono (fun y => (lemF c (u y)).2.2.2.1)
            _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        · calc _ ≤ ∫⁻ y, (((-((c : EReal) + u y)) ⊔ 0).toENNReal + ENNReal.ofReal c) ∂μ :=
                lintegral_mono (fun y => (lemF c (u y)).2.2.2.2)
            _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      have lemB : ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) (a b : X → ENNReal),
          Measurable a → Measurable b →
          ((∫⁻ x, a x ∂ν : ENNReal) : EReal) + -((∫⁻ x, b x ∂ν : ENNReal) : EReal)
            ≤ MDPFinance.Bellman.erealIntegral ν (fun x => (a x : EReal) + -(b x : EReal)) ∧
          (∫⁻ x, a x ∂ν ≠ ⊤ → ((∫⁻ x, a x ∂ν : ENNReal) : EReal) + -((∫⁻ x, b x ∂ν : ENNReal) : EReal)
            = MDPFinance.Bellman.erealIntegral ν (fun x => (a x : EReal) + -(b x : EReal))) := by
        intro X _ ν a b ha hb
        unfold MDPFinance.Bellman.erealIntegral
        apply lemC
        · have key := lintegral_congr (μ := ν) (fun y => (lemD (a y) (b y)).1)
          rw [lintegral_add_left ha, lintegral_add_left hb] at key
          exact key
        · exact lintegral_mono (fun y => (lemD (a y) (b y)).2.1)
        · exact lintegral_mono (fun y => (lemD (a y) (b y)).2.2)
      have prMeas : ∀ {E A : Type} [MeasurableSpace E] [MeasurableSpace A] (r : ℕ → E × A → ℝ)
          (n k : ℕ), (∀ i < k, Measurable (r (n + i))) → ∀ (g : E → ℝ), Measurable g →
          Measurable (pathReward r g n 0 k) := by
        intro E A _ _ r n k
        induction k with
        | zero => intro _ g hg; exact hg.comp (MDPFinance.Bellman.measurable_histState _)
        | succ k ih =>
          intro hr g hg
          have h1 := ih (fun i hi => hr i (by omega)) (fun _ => 0) measurable_const
          have h2 := hr k (by omega)
          have : Measurable (fun p : MDPFinance.Bellman.Hist E A (0 + k) × A × E =>
              pathReward r (fun _ => 0) n 0 k p.1 + r (n + k) (MDPFinance.Bellman.histState (0 + k) p.1, p.2.1) + g p.2.2) :=
            ((h1.comp measurable_fst).add (h2.comp ((MDPFinance.Bellman.measurable_histState _).comp measurable_fst |>.prodMk
              (measurable_fst.comp measurable_snd)))).add (hg.comp (measurable_snd.comp measurable_snd))
          exact this
      have prSplit : ∀ {E A : Type} (r : ℕ → E × A → ℝ) (g : E → ℝ) (n k : ℕ) (h : MDPFinance.Bellman.Hist E A (0 + k)),
          pathReward r g n 0 k h = pathReward r (fun _ => 0) n 0 k h + g (MDPFinance.Bellman.histState (0 + k) h) := by
        intro E A r g n k h
        cases k with
        | zero => simp [pathReward]
        | succ k =>
          obtain ⟨h1, a, x⟩ := h
          simp [pathReward, MDPFinance.Bellman.histState]
      have prMono : ∀ {E A : Type} (r r' : ℕ → E × A → ℝ) (n k : ℕ), (∀ i xa, r i xa ≤ r' i xa) →
          ∀ (g g' : E → ℝ), (∀ x, g x ≤ g' x) → ∀ h, pathReward r g n 0 k h ≤ pathReward r' g' n 0 k h := by
        intro E A r r' n k hr
        induction k with
        | zero => intro g g' hg h; exact hg _
        | succ k ih =>
          intro g g' hg h
          obtain ⟨h1, a, x⟩ := h
          have := ih (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) h1
          simp only [pathReward]
          linarith [hr (n + k) (MDPFinance.Bellman.histState (0 + k) h1, a), hg x]
      have prNonneg : ∀ {E A : Type} (r : ℕ → E × A → ℝ) (n k : ℕ), (∀ i xa, 0 ≤ r i xa) →
          ∀ (g : E → ℝ), (∀ x, 0 ≤ g x) → ∀ h, 0 ≤ pathReward r g n 0 k h := by
        intro E A r n k hr
        induction k with
        | zero => intro g hg h; exact hg _
        | succ k ih =>
          intro g hg h
          obtain ⟨h1, a, x⟩ := h
          have := ih (fun _ => 0) (fun _ => le_rfl) h1
          simp only [pathReward]
          linarith [hr (n + k) (MDPFinance.Bellman.histState (0 + k) h1, a), hg x]
      have stepS : ∀ {E A : Type} [MeasurableSpace E] [MeasurableSpace A] {N : ℕ}
          (M' : MarkovDecisionModel E A N) (π : BauerleRiederMDP.FiniteHorizon.Policy M') (n k : ℕ) (hk : n + k < N)
          (u : E → EReal), Measurable u → ∀ x : E,
          MDPFinance.Bellman.erealIntegral (pathKernel M' n 0 (markovRule π n) (k + 1) x)
              (fun h => ((pathReward M'.r (fun _ => 0) n 0 (k + 1) h : ℝ) : EReal)
                + u (MDPFinance.Bellman.histState (0 + (k + 1)) h))
            ≤ MDPFinance.Bellman.erealIntegral (pathKernel M' n 0 (markovRule π n) k x)
              (fun h => ((pathReward M'.r (fun _ => 0) n 0 k h : ℝ) : EReal)
                + MDPFinance.Bellman.Tf M' (n + k) u (π.1 ⟨n + k, hk⟩) (MDPFinance.Bellman.histState (0 + k) h)) ∧
          (∫⁻ h, ((((pathReward M'.r (fun _ => 0) n 0 (k + 1) h : ℝ) : EReal)
                + u (MDPFinance.Bellman.histState (0 + (k + 1)) h)) ⊔ 0).toENNReal
                ∂(pathKernel M' n 0 (markovRule π n) (k + 1) x) ≠ ⊤ →
           MDPFinance.Bellman.erealIntegral (pathKernel M' n 0 (markovRule π n) (k + 1) x)
              (fun h => ((pathReward M'.r (fun _ => 0) n 0 (k + 1) h : ℝ) : EReal)
                + u (MDPFinance.Bellman.histState (0 + (k + 1)) h))
            = MDPFinance.Bellman.erealIntegral (pathKernel M' n 0 (markovRule π n) k x)
              (fun h => ((pathReward M'.r (fun _ => 0) n 0 k h : ℝ) : EReal)
                + MDPFinance.Bellman.Tf M' (n + k) u (π.1 ⟨n + k, hk⟩) (MDPFinance.Bellman.histState (0 + k) h))) := by
        intro E A _ _ N M' π n k hk u hu x
        have hκ : pathKernel M' n 0 (markovRule π n) (k + 1) =
            stepKernel M' (n + k) (0 + k) (markovRule π n k hk).1 (markovRule π n k hk).2 ∘ₖ
              pathKernel M' n 0 (markovRule π n) k := by
          simp only [pathKernel, dif_pos hk]
        set F : MDPFinance.Bellman.Hist E A (0 + (k + 1)) → EReal := fun h =>
          ((pathReward M'.r (fun _ => 0) n 0 (k + 1) h : ℝ) : EReal) + u (MDPFinance.Bellman.histState (0 + (k + 1)) h)
          with hF
        have hFm : Measurable F :=
          (prMeas M'.r n (k + 1) (fun i hi => M'.hr_meas _ (by omega)) _ measurable_const).coe_real_ereal.add
            (hu.comp (MDPFinance.Bellman.measurable_histState _))
        set st := stepKernel M' (n + k) (0 + k) (markovRule π n k hk).1 (markovRule π n k hk).2
        set κ := pathKernel M' n 0 (markovRule π n) k
        have hP : ∫⁻ h : MDPFinance.Bellman.Hist E A (0 + (k + 1)), (F h ⊔ 0).toENNReal ∂((st ∘ₖ κ) x) =
            ∫⁻ h, (∫⁻ p : MDPFinance.Bellman.Hist E A (0 + (k + 1)), (F p ⊔ 0).toENNReal ∂(st h)) ∂(κ x) :=
          Kernel.lintegral_comp _ _ _ (mp _ hFm)
        have hN : ∫⁻ h : MDPFinance.Bellman.Hist E A (0 + (k + 1)), ((-F h) ⊔ 0).toENNReal ∂((st ∘ₖ κ) x) =
            ∫⁻ h, (∫⁻ p : MDPFinance.Bellman.Hist E A (0 + (k + 1)), ((-F p) ⊔ 0).toENNReal ∂(st h)) ∂(κ x) :=
          Kernel.lintegral_comp _ _ _ (mn _ hFm)
        have hB := lemB (κ x) (fun h => ∫⁻ p, (F p ⊔ 0).toENNReal ∂(st h))
          (fun h => ∫⁻ p, ((-F p) ⊔ 0).toENNReal ∂(st h))
          ((mp _ hFm).lintegral_kernel) ((mn _ hFm).lintegral_kernel)
        have hinner : (fun h => ((∫⁻ p, (F p ⊔ 0).toENNReal ∂(st h) : ENNReal) : EReal)
            + -((∫⁻ p, ((-F p) ⊔ 0).toENNReal ∂(st h) : ENNReal) : EReal)) =
            (fun h => ((pathReward M'.r (fun _ => 0) n 0 k h : ℝ) : EReal)
                + MDPFinance.Bellman.Tf M' (n + k) u (π.1 ⟨n + k, hk⟩) (MDPFinance.Bellman.histState (0 + k) h)) := by
          funext h
          have : IsProbabilityMeasure (M'.Q (n + k) (MDPFinance.Bellman.histState (0 + k) h, π.1 ⟨n + k, hk⟩ (MDPFinance.Bellman.histState (0 + k) h))) :=
            M'.hQ_prob _ hk _
          rw [stepL M' (n + k) (0 + k) _ _ hk _ (mp _ hFm), stepL M' (n + k) (0 + k) _ _ hk _ (mn _ hFm)]
          have e := lemA _ this (pathReward M'.r (fun _ => 0) n 0 k h +
              M'.r (n + k) (MDPFinance.Bellman.histState (0 + k) h, π.1 ⟨n + k, hk⟩ (MDPFinance.Bellman.histState (0 + k) h)) + 0) u hu
          calc _ = MDPFinance.Bellman.erealIntegral (M'.Q (n + k) (MDPFinance.Bellman.histState (0 + k) h, π.1 ⟨n + k, hk⟩ (MDPFinance.Bellman.histState (0 + k) h)))
                (fun y => ((pathReward M'.r (fun _ => 0) n 0 k h +
              M'.r (n + k) (MDPFinance.Bellman.histState (0 + k) h, π.1 ⟨n + k, hk⟩ (MDPFinance.Bellman.histState (0 + k) h)) + 0 : ℝ) : EReal) + u y) := rfl
            _ = _ := e
            _ = _ := by simp only [MDPFinance.Bellman.Tf, MDPFinance.Bellman.L, add_zero, EReal.coe_add, add_assoc]
        rw [hκ]
        unfold MDPFinance.Bellman.erealIntegral
        rw [hP, hN]
        refine ⟨?_, fun hfin => ?_⟩
        · have := hB.1; unfold MDPFinance.Bellman.erealIntegral at this; rw [hinner] at this; exact this
        · have := hB.2 (by exact hfin); unfold MDPFinance.Bellman.erealIntegral at this; rw [hinner] at this
          exact this
      have stepJ : ∀ {E A : Type} [MeasurableSpace E] [MeasurableSpace A] {N : ℕ}
          (M' : MarkovDecisionModel E A N) (π : BauerleRiederMDP.FiniteHorizon.Policy M') (n k : ℕ) (hk : n + k < N)
          (u : E → ENNReal), Measurable u → ∀ x : E,
          ∫⁻ h, (ENNReal.ofReal (pathReward (fun i xa => max (M'.r i xa) 0) (fun _ => 0) n 0 (k + 1) h)
                + u (MDPFinance.Bellman.histState (0 + (k + 1)) h)) ∂(pathKernel M' n 0 (markovRule π n) (k + 1) x)
            = ∫⁻ h, (ENNReal.ofReal (pathReward (fun i xa => max (M'.r i xa) 0) (fun _ => 0) n 0 k h)
                + (ENNReal.ofReal (max (M'.r (n + k) (MDPFinance.Bellman.histState (0 + k) h,
                      π.1 ⟨n + k, hk⟩ (MDPFinance.Bellman.histState (0 + k) h))) 0)
                  + ∫⁻ z, u z ∂(M'.Q (n + k) (MDPFinance.Bellman.histState (0 + k) h,
                      π.1 ⟨n + k, hk⟩ (MDPFinance.Bellman.histState (0 + k) h)))))
                ∂(pathKernel M' n 0 (markovRule π n) k x) := by
        intro E A _ _ N M' π n k hk u hu x
        have hκ : pathKernel M' n 0 (markovRule π n) (k + 1) =
            stepKernel M' (n + k) (0 + k) (markovRule π n k hk).1 (markovRule π n k hk).2 ∘ₖ
              pathKernel M' n 0 (markovRule π n) k := by
          simp only [pathKernel, dif_pos hk]
        have hrm : ∀ i < k + 1, Measurable (fun xa => max (M'.r (n + i) xa) 0) :=
          fun i hi => (M'.hr_meas _ (by omega)).max measurable_const
        have hFm : Measurable (fun h : MDPFinance.Bellman.Hist E A (0 + (k + 1)) =>
            ENNReal.ofReal (pathReward (fun i xa => max (M'.r i xa) 0) (fun _ => 0) n 0 (k + 1) h)
                + u (MDPFinance.Bellman.histState (0 + (k + 1)) h)) :=
          (prMeas _ n (k + 1) hrm _ measurable_const).ennreal_ofReal.add
            (hu.comp (MDPFinance.Bellman.measurable_histState _))
        rw [hκ]
        refine (Kernel.lintegral_comp _ _ _ hFm).trans (lintegral_congr fun h => ?_)
        have : IsProbabilityMeasure (M'.Q (n + k) (MDPFinance.Bellman.histState (0 + k) h,
            π.1 ⟨n + k, hk⟩ (MDPFinance.Bellman.histState (0 + k) h))) := M'.hQ_prob _ hk _
        refine Eq.trans (stepL M' (n + k) (0 + k) _ _ hk _ hFm h) ?_
        have hS := prNonneg (fun i xa => max (M'.r i xa) 0) n k (fun _ _ => le_max_right _ _)
          (fun _ => 0) (fun _ => le_rfl) h
        calc _ = ∫⁻ z, (ENNReal.ofReal (pathReward (fun i xa => max (M'.r i xa) 0) (fun _ => 0) n 0 k h
                + max (M'.r (n + k) (MDPFinance.Bellman.histState (0 + k) h,
                      π.1 ⟨n + k, hk⟩ (MDPFinance.Bellman.histState (0 + k) h))) 0 + 0) + u z)
              ∂(M'.Q (n + k) (MDPFinance.Bellman.histState (0 + k) h,
                      π.1 ⟨n + k, hk⟩ (MDPFinance.Bellman.histState (0 + k) h))) := rfl
          _ = _ := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, add_zero,
              ENNReal.ofReal_add hS (le_max_right _ _), add_assoc]
      have lemMono : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (u v : X → EReal),
          (∀ x, u x ≤ v x) → MDPFinance.Bellman.erealIntegral μ u ≤ MDPFinance.Bellman.erealIntegral μ v := by
        intro X _ μ u v huv
        unfold MDPFinance.Bellman.erealIntegral
        refine add_le_add ?_ ?_
        · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono fun x =>
            EReal.toENNReal_le_toENNReal (sup_le_sup_right (huv x) 0))
        · exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono fun x =>
            EReal.toENNReal_le_toENNReal (sup_le_sup_right (EReal.neg_le_neg_iff.mpr (huv x)) 0)))
      have recon : ∀ t : EReal, ((t ⊔ 0).toENNReal : EReal) + -(((-t) ⊔ 0).toENNReal : EReal) = t := by
        intro t
        simp only [supz]
        induction t using EReal.rec with
        | bot => simp
        | top => simp
        | coe s =>
          rw [← EReal.coe_neg]
          simp only [EReal.real_coe_toENNReal]
          rcases le_total s 0 with h | h
          · rw [ENNReal.ofReal_of_nonpos h, ← EReal.coe_ennreal_toReal (ENNReal.ofReal_ne_top (r := -s)),
              ENNReal.toReal_ofReal (by linarith)]
            simp
          · rw [ENNReal.ofReal_of_nonpos (by linarith : -s ≤ 0),
              ← EReal.coe_ennreal_toReal (ENNReal.ofReal_ne_top (r := s)), ENNReal.toReal_ofReal h]
            simp
      have dirac0 : ∀ {E A : Type} [MeasurableSpace E] [MeasurableSpace A] {N : ℕ}
          (M' : MarkovDecisionModel E A N) (π : BauerleRiederMDP.FiniteHorizon.Policy M') (n : ℕ)
          (u : E → EReal), Measurable u → ∀ x : E,
          MDPFinance.Bellman.erealIntegral (pathKernel M' n 0 (markovRule π n) 0 x)
              (fun h => ((pathReward M'.r (fun _ => 0) n 0 0 h : ℝ) : EReal)
                + u (MDPFinance.Bellman.histState (0 + 0) h)) = u x := by
        intro E A _ _ N M' π n u hu x
        have hum : Measurable (fun h : MDPFinance.Bellman.Hist E A (0 + 0) => ((pathReward M'.r (fun _ => 0) n 0 0 h : ℝ) : EReal)
                + u (MDPFinance.Bellman.histState (0 + 0) h)) :=
          (prMeas M'.r n 0 (fun i hi => absurd hi (Nat.not_lt_zero _)) _ measurable_const).coe_real_ereal.add
            (hu.comp (MDPFinance.Bellman.measurable_histState _))
        unfold MDPFinance.Bellman.erealIntegral
        have hid : pathKernel M' n 0 (markovRule π n) 0 x =
            Measure.dirac (show MDPFinance.Bellman.Hist E A (0 + 0) from x) := Kernel.id_apply _
        rw [hid]
        rw [lintegral_dirac' _ (mp _ hum), lintegral_dirac' _ (mn _ hum)]
        have : pathReward M'.r (fun _ => 0) n 0 0 x = 0 := rfl
        rw [this, EReal.coe_zero, zero_add]
        exact recon (u x)
      have diracJ : ∀ {E A : Type} [MeasurableSpace E] [MeasurableSpace A] {N : ℕ}
          (M' : MarkovDecisionModel E A N) (π : BauerleRiederMDP.FiniteHorizon.Policy M') (n : ℕ)
          (u : E → ENNReal), Measurable u → ∀ x : E,
          ∫⁻ h, (ENNReal.ofReal (pathReward (fun i xa => max (M'.r i xa) 0) (fun _ => 0) n 0 0 h)
                + u (MDPFinance.Bellman.histState (0 + 0) h)) ∂(pathKernel M' n 0 (markovRule π n) 0 x) = u x := by
        intro E A _ _ N M' π n u hu x
        have hid : pathKernel M' n 0 (markovRule π n) 0 x =
            Measure.dirac (show MDPFinance.Bellman.Hist E A (0 + 0) from x) := Kernel.id_apply _
        rw [hid]
        have hum : Measurable (fun h : MDPFinance.Bellman.Hist E A (0 + 0) =>
            ENNReal.ofReal (pathReward (fun i xa => max (M'.r i xa) 0) (fun _ => 0) n 0 0 h)
                + u (MDPFinance.Bellman.histState (0 + 0) h)) :=
          (prMeas _ n 0 (fun i hi => absurd hi (Nat.not_lt_zero _)) _ measurable_const).ennreal_ofReal.add
            (hu.comp (MDPFinance.Bellman.measurable_histState _))
        rw [lintegral_dirac' _ hum]
        have : pathReward (fun i xa => max (M'.r i xa) 0) (fun _ => 0) n 0 0 x = 0 := rfl
        rw [this, ENNReal.ofReal_zero, zero_add]; rfl
      have lemG : ∀ (r : ℝ) (P Nn : ENNReal),
          (((r : EReal) + ((P : EReal) + -(Nn : EReal))) ⊔ 0).toENNReal ≤ ENNReal.ofReal (max r 0) + P := by
        intro r P Nn
        rw [supz]
        have h1 : (r : EReal) + ((P : EReal) + -(Nn : EReal)) ≤ ((ENNReal.ofReal (max r 0) + P : ENNReal) : EReal) := by
          rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (le_max_right r 0)]
          refine add_le_add (EReal.coe_le_coe_iff.mpr (le_max_left _ _)) ?_
          calc (P : EReal) + -(Nn : EReal) ≤ (P : EReal) + 0 :=
                add_le_add le_rfl (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg _) |>.trans (by simp))
            _ = _ := add_zero _
        exact (EReal.toENNReal_le_toENNReal h1).trans (by rw [EReal.toENNReal_coe])
      obtain ⟨hIM, hDel, hgIM, hTT, hMax⟩ := hSAN
      intro n hn x
      obtain ⟨w, wN, wrec⟩ : ∃ w : ℕ → SE → EReal, w N = (fun y => (M.g y : EReal)) ∧
          ∀ m < N, w m = MDPFinance.Bellman.T M m (w (m + 1)) := by
        let vb : ℕ → SE → EReal := fun j => Nat.rec (fun y => (M.g y : EReal))
          (fun j v => MDPFinance.Bellman.T M (N - (j + 1)) v) j
        refine ⟨fun m => vb (N - m), ?_, ?_⟩
        · show vb (N - N) = _
          rw [Nat.sub_self]; rfl
        · intro m hm
          show vb (N - m) = MDPFinance.Bellman.T M m (vb (N - (m + 1)))
          rw [show N - m = (N - (m + 1)) + 1 by omega]
          show MDPFinance.Bellman.T M (N - (N - (m + 1) + 1)) (vb (N - (m + 1))) = _
          rw [show N - (N - (m + 1) + 1) = m by omega]
      have wmem : ∀ m ≤ N, w m ∈ {v | v ∈ IBbPlus b ∧ P v} := by
        suffices H : ∀ j, ∀ m, N - m = j → m ≤ N → w m ∈ {v | v ∈ IBbPlus b ∧ P v} from
          fun m hm => H _ m rfl hm
        intro j
        induction j with
        | zero =>
          intro m h1 h2
          rw [show m = N by omega, wN]; exact hgIM
        | succ j ih =>
          intro m h1 h2
          have hm : m < N := by omega
          rw [wrec m hm]
          exact (hTT m hm (w (m + 1)) (ih (m + 1) (by omega) (by omega))).2
      have hmx : ∀ m < N, ∃ f ∈ Deltas m, MDPFinance.Bellman.IsMaximizer M m (w (m + 1)) f :=
        fun m hm => hMax m hm (w (m + 1)) (wmem (m + 1) (by omega))
      obtain ⟨fsel, fspec, fmeas⟩ : ∃ fsel : ℕ → SE → SA,
          (∀ m < N, MDPFinance.Bellman.IsMaximizer M m (w (m + 1)) (fsel m)) ∧ ∀ m, Measurable (fsel m) := by
        refine ⟨fun m => if hm : m < N then Classical.choose (hmx m hm) else Classical.choose (hmx n hn),
          fun m hm => ?_, fun m => ?_⟩
        · simp only [dif_pos hm]; exact (Classical.choose_spec (hmx m hm)).2
        · by_cases hm : m < N
          · simp only [dif_pos hm]; exact (Classical.choose_spec (hmx m hm)).2.1.1
          · simp only [dif_neg hm]; exact (Classical.choose_spec (hmx n hn)).2.1.1
      have fD : ∀ m < N, ∀ y, (y, fsel m y) ∈ M.D m := fun m hm y => (fspec m hm).1.2 y
      have fT : ∀ m < N, ∀ y, MDPFinance.Bellman.Tf M m (w (m + 1)) (fsel m) y = w m y := by
        intro m hm y; rw [wrec m hm]; exact congrFun (fspec m hm).2 y
      let πt : BauerleRiederMDP.FiniteHorizon.Policy Mt :=
        ⟨fun i => fsel i, fun i => ⟨fmeas i, fun y => by rw [hD i i.2]; exact fD i i.2 y⟩⟩
      obtain ⟨U, UN, Urec⟩ : ∃ U : ℕ → SE → ENNReal, (∀ y, U N y = ENNReal.ofReal (max (Mt.g y) 0)) ∧
          ∀ m < N, ∀ y, U m y = ENNReal.ofReal (max (Mt.r m (y, fsel m y)) 0)
            + ∫⁻ z, U (m + 1) z ∂(Mt.Q m (y, fsel m y)) := by
        let Ub : ℕ → SE → ENNReal := fun j => Nat.rec (fun y => ENNReal.ofReal (max (Mt.g y) 0))
          (fun j V y => ENNReal.ofReal (max (Mt.r (N - (j + 1)) (y, fsel (N - (j + 1)) y)) 0)
            + ∫⁻ z, V z ∂(Mt.Q (N - (j + 1)) (y, fsel (N - (j + 1)) y))) j
        refine ⟨fun m => Ub (N - m), fun y => ?_, fun m hm y => ?_⟩
        · show Ub (N - N) y = _
          rw [Nat.sub_self]; rfl
        · show Ub (N - m) y = ENNReal.ofReal (max (Mt.r m (y, fsel m y)) 0)
            + ∫⁻ z, Ub (N - (m + 1)) z ∂(Mt.Q m (y, fsel m y))
          rw [show N - m = (N - (m + 1)) + 1 by omega]
          show ENNReal.ofReal (max (Mt.r (N - (N - (m + 1) + 1)) (y, fsel (N - (N - (m + 1) + 1)) y)) 0)
            + ∫⁻ z, Ub (N - (m + 1)) z ∂(Mt.Q (N - (N - (m + 1) + 1)) (y, fsel (N - (N - (m + 1) + 1)) y)) = _
          rw [show N - (N - (m + 1) + 1) = m by omega]
      have Umeas : ∀ m ≤ N, Measurable (U m) := by
        suffices H : ∀ j, ∀ m, N - m = j → m ≤ N → Measurable (U m) from fun m hm => H _ m rfl hm
        intro j
        induction j with
        | zero =>
          intro m h1 h2
          rw [show m = N by omega, funext UN]
          exact (Mt.hg_meas.max measurable_const).ennreal_ofReal
        | succ j ih =>
          intro m h1 h2
          have hm : m < N := by omega
          rw [funext (Urec m hm)]
          exact (((Mt.hr_meas m hm).comp (measurable_id.prodMk (fmeas m))).max
            measurable_const).ennreal_ofReal.add
            (((ih (m + 1) (by omega) (by omega)).lintegral_kernel (κ := Mt.Q m)).comp
              (measurable_id.prodMk (fmeas m)))
      have Jchain : ∀ m, m ≤ N → ∀ k, m + k ≤ N → ∀ y,
          ∫⁻ h, (ENNReal.ofReal (pathReward (fun i xa => max (Mt.r i xa) 0) (fun _ => 0) m 0 k h)
                + U (m + k) (MDPFinance.Bellman.histState (0 + k) h))
              ∂(pathKernel Mt m 0 (markovRule πt m) k y) = U m y := by
        intro m hm k
        induction k with
        | zero => intro _ y; exact diracJ Mt πt m (U m) (Umeas m hm) y
        | succ k ih =>
          intro hk y
          refine Eq.trans (stepJ Mt πt m k (by omega) (U (m + (k + 1))) (Umeas _ (by omega)) y) ?_
          refine Eq.trans (lintegral_congr fun h => ?_) (ih (by omega) y)
          rw [Urec (m + k) (by omega)]
          rfl
      have Ufin : ∀ m ≤ N, ∀ y, U m y < ⊤ := by
        intro m hm y
        rw [← Jchain m hm (N - m) (by omega) y]
        calc _ = ∫⁻ h, ENNReal.ofReal (pathReward (fun i xa => max (Mt.r i xa) 0)
                (fun y => max (Mt.g y) 0) m 0 (N - m) h) ∂(pathKernel Mt m 0 (markovRule πt m) (N - m) y) := by
              refine lintegral_congr fun h => ?_
              rw [prSplit (fun i xa => max (Mt.r i xa) 0) (fun y => max (Mt.g y) 0) m (N - m) h,
                ENNReal.ofReal_add (prNonneg _ m _ (fun _ _ => le_max_right _ _) _ (fun _ => le_rfl) h)
                  (le_max_right _ _), show m + (N - m) = N by omega, UN]
          _ ≤ deltaN Mt m y := le_iSup (fun π : BauerleRiederMDP.FiniteHorizon.Policy Mt => ∫⁻ h, ENNReal.ofReal
              (pathReward (fun k xa => max (Mt.r k xa) 0) (fun y => max (Mt.g y) 0) m 0 (N - m) h)
              ∂(pathKernel Mt m 0 (markovRule π m) (N - m) y)) πt
          _ < ⊤ := hANt m hm y
      have cmpStep : ∀ m < N, (∀ y, (w (m + 1) y ⊔ 0).toENNReal ≤ U (m + 1) y) →
          ∀ y, w m y ≤ MDPFinance.Bellman.Tf Mt m (w (m + 1)) (fsel m) y := by
        intro m hm hU y
        rw [← fT m hm y]
        unfold MDPFinance.Bellman.Tf MDPFinance.Bellman.L
        rw [hr m hm _ (fD m hm y)]
        refine add_le_add le_rfl ?_
        have wm := wmem (m + 1) (by omega)
        refine hQ m hm _ (fD m hm y) (w (m + 1)) wm.1.1 wm.2
          ((hTT m hm (w (m + 1)) wm).1 _ (fD m hm y)) (Or.inl ?_)
        calc ∫⁻ x', (w (m + 1) x' ⊔ 0).toENNReal ∂(Mt.Q m (y, fsel m y))
              ≤ ∫⁻ z, U (m + 1) z ∂(Mt.Q m (y, fsel m y)) := lintegral_mono hU
          _ ≤ U m y := by rw [Urec m hm y]; exact le_add_self
          _ < ⊤ := Ufin m hm.le y
      have hcmp : ∀ m ≤ N, ∀ y, (w m y ⊔ 0).toENNReal ≤ U m y := by
        suffices H : ∀ j, ∀ m, N - m = j → m ≤ N → ∀ y, (w m y ⊔ 0).toENNReal ≤ U m y from
          fun m hm => H _ m rfl hm
        intro j
        induction j with
        | zero =>
          intro m h1 h2 y
          rw [show m = N by omega, wN, UN]
          simp only
          rw [hg y, supz, EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        | succ j ih =>
          intro m h1 h2 y
          have hm : m < N := by omega
          have h3 := ih (m + 1) (by omega) (by omega)
          calc (w m y ⊔ 0).toENNReal ≤ ((MDPFinance.Bellman.Tf Mt m (w (m + 1)) (fsel m) y) ⊔ 0).toENNReal :=
                EReal.toENNReal_le_toENNReal (sup_le_sup_right (cmpStep m hm h3 y) 0)
            _ ≤ ENNReal.ofReal (max (Mt.r m (y, fsel m y)) 0)
                  + ∫⁻ x', (w (m + 1) x' ⊔ 0).toENNReal ∂(Mt.Q m (y, fsel m y)) := lemG _ _ _
            _ ≤ ENNReal.ofReal (max (Mt.r m (y, fsel m y)) 0)
                  + ∫⁻ z, U (m + 1) z ∂(Mt.Q m (y, fsel m y)) := add_le_add le_rfl (lintegral_mono h3)
            _ = U m y := (Urec m hm y).symm
      have up : ∀ π : BauerleRiederMDP.FiniteHorizon.Policy M, Vpi M π n x ≤ w n x := by
        intro π
        have chain : ∀ k, n + k ≤ N → ∀ y, MDPFinance.Bellman.erealIntegral (pathKernel M n 0 (markovRule π n) k y)
            (fun h => ((pathReward M.r (fun _ => 0) n 0 k h : ℝ) : EReal)
              + w (n + k) (MDPFinance.Bellman.histState (0 + k) h)) ≤ w n y := by
          intro k
          induction k with
          | zero => intro _ y; exact (dirac0 M π n (w n) (wmem n hn.le).1.1 y).le
          | succ k ih =>
            intro hk y
            have hk' : n + k < N := by omega
            refine ((stepS M π n k hk' (w (n + (k + 1))) (wmem _ (by omega)).1.1 y).1).trans ?_
            refine (lemMono _ _ _ (fun h => ?_)).trans (ih (by omega) y)
            refine add_le_add le_rfl ?_
            rw [wrec (n + k) hk']
            exact le_iSup₂ (f := fun a _ => MDPFinance.Bellman.L M (n + k) (w (n + k + 1))
              (MDPFinance.Bellman.histState (0 + k) h, a)) (π.1 ⟨n + k, hk'⟩ (MDPFinance.Bellman.histState (0 + k) h))
              ((π.2 ⟨n + k, hk'⟩).2 _)
        calc Vpi M π n x = MDPFinance.Bellman.erealIntegral (pathKernel M n 0 (markovRule π n) (N - n) x)
                  (fun h => ((pathReward M.r (fun _ => 0) n 0 (N - n) h : ℝ) : EReal)
                    + w (n + (N - n)) (MDPFinance.Bellman.histState (0 + (N - n)) h)) := by
              unfold Vpi; congr 1; funext h
              rw [prSplit M.r M.g n (N - n) h, show n + (N - n) = N by omega, wN, EReal.coe_add]
          _ ≤ w n x := chain (N - n) (by omega) x
      have low : w n x ≤ Vpi Mt πt n x := by
        have chain : ∀ k, n + k ≤ N → ∀ y, w n y ≤ MDPFinance.Bellman.erealIntegral (pathKernel Mt n 0 (markovRule πt n) k y)
            (fun h => ((pathReward Mt.r (fun _ => 0) n 0 k h : ℝ) : EReal)
              + w (n + k) (MDPFinance.Bellman.histState (0 + k) h)) := by
          intro k
          induction k with
          | zero => intro _ y; exact (dirac0 Mt πt n (w n) (wmem n hn.le).1.1 y).ge
          | succ k ih =>
            intro hk y
            have hk' : n + k < N := by omega
            refine (ih (by omega) y).trans ?_
            refine (lemMono _ _ _ (fun h => add_le_add le_rfl
              (cmpStep (n + k) hk' (hcmp (n + k + 1) (by omega)) _))).trans ?_
            refine le_of_eq ((stepS Mt πt n k hk' (w (n + (k + 1))) (wmem _ (by omega)).1.1 y).2 ?_).symm
            apply ne_of_lt
            calc _ ≤ ∫⁻ h, (ENNReal.ofReal (pathReward (fun i xa => max (Mt.r i xa) 0) (fun _ => 0) n 0 (k + 1) h)
                  + U (n + (k + 1)) (MDPFinance.Bellman.histState (0 + (k + 1)) h))
                  ∂(pathKernel Mt n 0 (markovRule πt n) (k + 1) y) := lintegral_mono fun h => ?_
              _ = U n y := Jchain n hn.le (k + 1) hk y
              _ < ⊤ := Ufin n hn.le y
            calc _ ≤ (w (n + (k + 1)) (MDPFinance.Bellman.histState (0 + (k + 1)) h) ⊔ 0).toENNReal
                  + ENNReal.ofReal (pathReward Mt.r (fun _ => 0) n 0 (k + 1) h) := (lemF _ _).2.1
              _ ≤ U (n + (k + 1)) (MDPFinance.Bellman.histState (0 + (k + 1)) h)
                  + ENNReal.ofReal (pathReward (fun i xa => max (Mt.r i xa) 0) (fun _ => 0) n 0 (k + 1) h) :=
                add_le_add (hcmp _ hk _) (ENNReal.ofReal_le_ofReal (prMono Mt.r (fun i xa => max (Mt.r i xa) 0) n (k + 1)
                  (fun i xa => le_max_left _ _) _ _ (fun _ => le_rfl) h))
              _ = _ := add_comm _ _
        calc w n x ≤ _ := chain (N - n) (by omega) x
          _ = Vpi Mt πt n x := by
              unfold Vpi; congr 1; funext h
              rw [prSplit Mt.r Mt.g n (N - n) h, show n + (N - n) = N by omega, wN, EReal.coe_add, hg]
      calc V M n x = ⨆ π, Vpi M π n x := rfl
        _ ≤ w n x := iSup_le up
        _ ≤ Vpi Mt πt n x := low
        _ ≤ V Mt n x := le_iSup (fun π => Vpi Mt π n x) πt
