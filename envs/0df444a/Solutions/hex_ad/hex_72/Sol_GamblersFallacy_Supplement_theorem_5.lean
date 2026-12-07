-- Prove2me | solution 1 for GamblersFallacy.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:34:31.511425+00:00
-- url     : https://prove2.me/submissions/d69fcda0-c19e-445a-8e2d-e0946d159d80

import Mathlib
import Definitions.hex_36.hex_65.Def_GamblersFallacy_Supplement_RenewalLaw
import Definitions.hex_2f.hex_95.Def_GamblersFallacy_Supplement_CPUGS
import Definitions.hex_1f.hex_d7.Def_GamblersFallacy_Supplement_ContinuousSBS

open GamblersFallacy
open GamblersFallacy.Supplement

open MeasureTheory ProbabilityTheory

/-- **Theorem 5 (corrected: tail term of `p̃_j(n, θ)` and truncated-cycle holding term) — the
expected CPUGS of the SBS policy under continuous demand.**
S. Bi, L. He, C.-P. Teo, *Taming the Long Tail: The Gambler's Fallacy in Intermittent Demand
Management*, MSOM (2023), doi:10.1287/msom.2023.1217, Theorem 5, p.22 (proof EC.2.5, p.ec6):
"Starting from an initial state after nonzero demand, over a finite horizon of n periods, the
expected CPUGS can be expressed by the cycle cost with the biased estimates p̃_j(n, θ):
E[C(π^sd)] = Σ_{j∈[J]} ∫_θ p̃_j(n, θ) (Σ_{ℓ=1}^{j−1} hS_ℓ + h(S_j − θ)⁺ + b(θ − S_j)⁺)/θ dθ."

Let the cycles `(Z_t, Y_t)`, `t ≥ 1`, be i.i.d.: `P(Z = j) = p_j` and, given `Z = j`, `Y` has the
density `f_j` on `(0, ∞)`. Let `h, b ≥ 0`, `S_j ≥ 0` for `j ∈ [J]`, and `n ≥ 1`. Then
`E[CPUGS] = Σ_{j∈[J]} ∫_{θ>0} p̃_j(n, θ) C_θj / θ dθ + E[truncated-cycle holding term]`, with
`p̃_j(n, θ)` the corrected biased density `biasedDensity`.

**Correction.** (a) In the printed `p̃_j(n, θ)` the last-cycle term
`χ(Σ_{s=1}^τ Z_s = n − j) / ((Σ_{s∈[τ]} Y_s + θ)/θ)` lacks the factor `χ(Z_{τ+1} = j)` (the next
demand must arrive at `n`) and uses `θ` where the CPUGS denominator has `max{1, X_n} =
max{1, θ}`; it is replaced by `χ(Σ_{s=1}^τ Z_s = n − j) χ(Z_{τ+1} = j) θ / (Σ_{s∈[τ]} Y_s +
max{1, θ})`. (b) As in Theorem 4, the holding cost of a truncated last cycle is added. Counterexample
to the printed identity: `n = 1`, `J = 2`, `p = (1/2, 1/2)`, `f₁ = f₂` uniform on `(1, 2)`,
`h = 0`, `b = 1`, `S₁ = S₂ = 0`: the CPUGS has expectation `1/2`, the printed right side is `1`.

**Formalization Note.** Arbitrary probability space; `(Z t, Y t)` for `t ≥ 1` independent with law
`M.cycleLaw`; all expectations and the `θ`-integral are lower Lebesgue integrals in `ℝ≥0∞`, so
no integrability hypothesis is added (`C_θj/θ` need not be integrable near `0`). The paper's
`∫_θ` is over `(0, ∞)`, where the densities live. The monotonicity `S_{j−1} ≤ S_j` is not
needed and not assumed. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : ContinuousDemandModel) (Z : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ)
    (hZ : ∀ t, Measurable (Z t)) (hY : ∀ t, Measurable (Y t))
    (hind : iIndepFun (fun t ω => (Z (t + 1) ω, Y (t + 1) ω)) P)
    (hlaw : ∀ t, 1 ≤ t → P.map (fun ω => (Z t ω, Y t ω)) = M.cycleLaw)
    (h b : ℝ) (hh : 0 ≤ h) (hb : 0 ≤ b) (S : ℕ → ℝ) (hS : ∀ l ∈ Finset.Icc 1 M.law.J, 0 ≤ S l)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ ω, ENNReal.ofReal (cpugs h b S Z Y n ω) ∂P =
      (∑ j ∈ Finset.Icc 1 M.law.J, ∫⁻ θ in Set.Ioi 0,
        biasedDensity M P Z Y n j θ * ENNReal.ofReal (sbsCycleCost h b S θ j / θ)) +
      ∫⁻ ω, ENNReal.ofReal (truncatedHolding h S Z Y n ω) ∂P := by
        classical
        have INNER : ∀ j ∈ Finset.Icc 1 M.law.J, ∀ φ : ℕ × ℝ → ENNReal, Measurable φ →
            ∫⁻ v, (if v.1 = j then (1:ENNReal) else 0) * φ v ∂M.cycleLaw =
              ENNReal.ofReal (M.law.p j) * ∫⁻ θ, M.f j θ * φ (j, θ) := by
          intro j hj φ hφ
          have hmeas : Measurable (fun v : ℕ × ℝ => (if v.1 = j then (1:ENNReal) else 0) * φ v) := by
            refine Measurable.mul ?_ hφ
            exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const measurable_const
          unfold ContinuousDemandModel.cycleLaw
          rw [lintegral_finsetSum_measure]
          simp_rw [lintegral_smul_measure]
          rw [Finset.sum_eq_single j]
          · rw [lintegral_map hmeas measurable_prodMk_left]
            simp only [if_true, one_mul, smul_eq_mul]
            rw [lintegral_withDensity_eq_lintegral_mul _ (M.measurable_f j)
              (show Measurable (fun a : ℝ => φ (j, a)) from hφ.comp measurable_prodMk_left)]
            rfl
          · intro k _ hk
            rw [lintegral_map hmeas measurable_prodMk_left]
            simp [hk]
          · intro h'; exact absurd hj h'
        have KEY : ∀ t, 1 ≤ t → ∀ j ∈ Finset.Icc 1 M.law.J, ∀ G : (ℕ → ℕ × ℝ) → ENNReal, Measurable G →
            (∀ w c, G (Function.update w 0 c) = G w) →
            ∫⁻ ω, (if Z t ω = j then (1:ENNReal) else 0) * G (fun s => (Z s ω, Y s ω)) ∂P =
              ∫⁻ θ in Set.Ioi 0, M.f j θ * ∫⁻ ω, (if Z t ω = j then (1:ENNReal) else 0) *
                G (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ)) ∂P := by
          intro t ht j hj G hG hG0
          have ht0 : (0:ℕ) ≠ t := by omega
          set c0 : ℕ × ℝ := (0, 0) with hc0
          set U : Ω → (ℕ → ℕ × ℝ) := fun ω =>
            Function.update (Function.update (fun s => (Z s ω, Y s ω)) t c0) 0 c0 with hUdef
          set V : Ω → ℕ × ℝ := fun ω => (Z t ω, Y t ω) with hVdef
          have hU : Measurable U := by
            refine measurable_pi_lambda _ (fun s => ?_)
            simp only [hUdef, Function.update_apply]
            split_ifs
            · exact measurable_const
            · exact measurable_const
            · exact (hZ s).prodMk (hY s)
          have hV : Measurable V := (hZ t).prodMk (hY t)
          have hUV : IndepFun U V P := by
            rw [iIndepFun_iff_iIndep] at hind
            rw [IndepFun_iff_Indep]
            have hle : ∀ i, MeasurableSpace.comap (fun ω => (Z (i + 1) ω, Y (i + 1) ω)) inferInstance
                ≤ ‹MeasurableSpace Ω› :=
              fun i => (((hZ (i+1)).prodMk (hY (i+1)))).comap_le
            have := indep_iSup_of_disjoint hle hind (S := {t-1}ᶜ) (T := {t-1}) disjoint_compl_left
            refine indep_of_indep_of_le this ?_ ?_
            · rw [← measurable_iff_comap_le]
              refine @measurable_pi_lambda Ω ℕ (fun _ => ℕ × ℝ) (⨆ i ∈ ({t-1}ᶜ : Set ℕ),
                MeasurableSpace.comap (fun ω => (Z (i + 1) ω, Y (i + 1) ω)) inferInstance) _ U (fun s => ?_)
              simp only [hUdef, Function.update_apply]
              split_ifs with h1 h2
              · exact measurable_const
              · exact measurable_const
              · have hs : s - 1 ∈ ({t-1}ᶜ : Set ℕ) := by simp; omega
                have : Measurable[MeasurableSpace.comap (fun ω => (Z (s - 1 + 1) ω, Y (s - 1 + 1) ω))
                    inferInstance] (fun ω => (Z s ω, Y s ω)) := by
                  have e : s - 1 + 1 = s := by omega
                  rw [e]; exact comap_measurable _
                exact this.mono (le_iSup₂ (f := fun i (_ : i ∈ ({t-1}ᶜ : Set ℕ)) =>
                  MeasurableSpace.comap (fun ω => (Z (i + 1) ω, Y (i + 1) ω)) inferInstance) (s-1) hs) le_rfl
            · rw [← measurable_iff_comap_le]
              have : Measurable[MeasurableSpace.comap (fun ω => (Z (t - 1 + 1) ω, Y (t - 1 + 1) ω))
                  inferInstance] V := by
                have e : t - 1 + 1 = t := by omega
                simp only [hVdef]; rw [e]; exact comap_measurable _
              exact this.mono (le_iSup₂ (f := fun i (_ : i ∈ ({t-1} : Set ℕ)) =>
                MeasurableSpace.comap (fun ω => (Z (i + 1) ω, Y (i + 1) ω)) inferInstance) (t-1)
                (Set.mem_singleton _)) le_rfl
          have hκ : P.map V = M.cycleLaw := hlaw t ht
          have hprod : P.map (fun ω => (U ω, V ω)) = (P.map U).prod (P.map V) :=
            (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hUV
          have hjoint : Measurable (fun p : (ℕ → ℕ × ℝ) × ℝ => G (Function.update p.1 t (j, p.2))) :=
            hG.comp (measurable_update'.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
          have htrans : ∀ F : (ℕ → ℕ × ℝ) × (ℕ × ℝ) → ENNReal, Measurable F →
              ∫⁻ ω, F (U ω, V ω) ∂P = ∫⁻ u, ∫⁻ v, F (u, v) ∂M.cycleLaw ∂(P.map U) := by
            intro F hF
            rw [← lintegral_map hF (hU.prodMk hV), hprod, lintegral_prod _ hF.aemeasurable, hκ]
          have hL : ∫⁻ ω, (if Z t ω = j then (1:ENNReal) else 0) * G (fun s => (Z s ω, Y s ω)) ∂P
              = ∫⁻ u, (ENNReal.ofReal (M.law.p j) * ∫⁻ θ, M.f j θ * G (Function.update u t (j, θ)))
                ∂(P.map U) := by
            have hF : Measurable (fun p : (ℕ → ℕ × ℝ) × (ℕ × ℝ) =>
                (if p.2.1 = j then (1:ENNReal) else 0) * G (Function.update p.1 t p.2)) := by
              refine Measurable.mul ?_ (hG.comp measurable_update')
              exact Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
                measurable_const) measurable_const measurable_const
            have e : ∀ ω, (if Z t ω = j then (1:ENNReal) else 0) * G (fun s => (Z s ω, Y s ω)) =
                (if (V ω).1 = j then (1:ENNReal) else 0) * G (Function.update (U ω) t (V ω)) := by
              intro ω
              congr 1
              rw [← hG0 (fun s => (Z s ω, Y s ω)) c0]
              congr 1
              funext s
              by_cases h1 : s = t
              · subst h1
                have : s ≠ 0 := by omega
                simp [hUdef, hVdef, Function.update_apply, this]
              · by_cases h2 : s = 0
                · simp [hUdef, Function.update_apply, h1, h2, ht0]
                · simp [hUdef, Function.update_apply, h1, h2]
            rw [lintegral_congr e, htrans _ hF]
            refine lintegral_congr (fun u => ?_)
            exact INNER j hj (fun v => G (Function.update u t v))
              (hG.comp (measurable_update'.comp (measurable_const.prodMk measurable_id)))
          have hR : ∀ θ, ∫⁻ ω, (if Z t ω = j then (1:ENNReal) else 0) *
                G (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ)) ∂P
              = ∫⁻ u, ENNReal.ofReal (M.law.p j) * G (Function.update u t (j, θ)) ∂(P.map U) := by
            intro θ
            have hF : Measurable (fun p : (ℕ → ℕ × ℝ) × (ℕ × ℝ) =>
                (if p.2.1 = j then (1:ENNReal) else 0) * G (Function.update p.1 t (j, θ))) := by
              refine Measurable.mul ?_ ((hjoint.comp (measurable_id.prodMk measurable_const)).comp
                measurable_fst)
              exact Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
                measurable_const) measurable_const measurable_const
            have e : ∀ ω, (if Z t ω = j then (1:ENNReal) else 0) *
                  G (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ)) =
                (if (V ω).1 = j then (1:ENNReal) else 0) * G (Function.update (U ω) t (j, θ)) := by
              intro ω
              congr 1
              rw [← hG0 (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ)) c0]
              congr 1
              funext s
              by_cases h1 : s = t
              · subst h1
                have : s ≠ 0 := by omega
                simp [hUdef, Function.update_apply, this]
              · by_cases h2 : s = 0
                · simp [hUdef, Function.update_apply, h1, h2, ht0]
                · simp [hUdef, Function.update_apply, h1, h2]
            rw [lintegral_congr e, htrans _ hF]
            refine lintegral_congr (fun u => ?_)
            refine (INNER j hj (fun _ => G (Function.update u t (j, θ))) measurable_const).trans ?_
            rw [lintegral_mul_const _ (M.measurable_f j), M.lintegral_f j hj, one_mul]
          rw [hL, setLIntegral_congr_fun measurableSet_Ioi (fun θ _ => by rw [hR θ])]
          have hstep1 : ∀ u, ENNReal.ofReal (M.law.p j) * ∫⁻ θ, M.f j θ * G (Function.update u t (j, θ)) =
              ∫⁻ θ, ENNReal.ofReal (M.law.p j) * (M.f j θ * G (Function.update u t (j, θ))) := fun u =>
            (lintegral_const_mul _ ((M.measurable_f j).mul
              (hjoint.comp (measurable_const.prodMk measurable_id)))).symm
          rw [lintegral_congr hstep1]
          rw [lintegral_lintegral_swap (f := fun u θ => ENNReal.ofReal (M.law.p j) *
              (M.f j θ * G (Function.update u t (j, θ))))
            (measurable_const.mul (((M.measurable_f j).comp measurable_snd).mul hjoint)).aemeasurable]
          rw [setLIntegral_eq_of_support_subset]
          · refine lintegral_congr (fun θ => ?_)
            rw [← lintegral_const_mul _ (show Measurable (fun u : ℕ → ℕ × ℝ =>
              ENNReal.ofReal (M.law.p j) * G (Function.update u t (j, θ))) from measurable_const.mul
              (hjoint.comp (measurable_id.prodMk measurable_const)))]
            refine lintegral_congr (fun u => ?_)
            ring
          · intro θ hθ
            simp only [Set.mem_Ioi]
            by_contra hc
            apply hθ
            simp [M.f_eq_zero j θ (not_lt.mp hc)]
        obtain ⟨AE, hAE⟩ : ∃ AE : ℕ → (ℕ → ℕ × ℝ) → ℕ, ∀ k w, AE k w = ∑ s ∈ Finset.Icc 1 k, (w s).1 :=
          ⟨_, fun _ _ => rfl⟩
        obtain ⟨τE, hτE⟩ : ∃ τE : (ℕ → ℕ × ℝ) → ℕ, ∀ w,
            τE w = Nat.findGreatest (fun k => AE k w ≤ n - 1) n := ⟨_, fun _ => rfl⟩
        obtain ⟨XE, hXE⟩ : ∃ XE : (ℕ → ℕ × ℝ) → ℝ, ∀ w,
            XE w = if AE (τE w + 1) w = n then (w (τE w + 1)).2 else 0 := ⟨_, fun _ => rfl⟩
        have hAEm : ∀ k, Measurable (AE k) := by
          intro k
          have : AE k = fun w => ∑ s ∈ Finset.Icc 1 k, (w s).1 := funext (hAE k)
          rw [this]; exact Finset.measurable_sum _ (fun s _ => (measurable_pi_apply s).fst)
        have hcompE : ∀ {β : Type} [MeasurableSpace β] (F : ℕ → (ℕ → ℕ × ℝ) → β),
            (∀ m, Measurable (F m)) →
            ∀ σ : (ℕ → ℕ × ℝ) → ℕ, Measurable σ → Measurable (fun w => F (σ w) w) := by
          intro β _ F hF σ hσ
          have : Measurable (fun p : (ℕ → ℕ × ℝ) × ℕ => F p.2 p.1) :=
            measurable_from_prod_countable_left (fun m => hF m)
          exact this.comp (measurable_id.prodMk hσ)
        have hτEm : Measurable τE := by
          have key : ∀ m, Measurable (fun w => Nat.findGreatest (fun k => AE k w ≤ n - 1) m) := by
            intro m
            induction m with
            | zero => simp only [Nat.findGreatest_zero]; exact measurable_const
            | succ m ih =>
              simp only [Nat.findGreatest_succ]
              exact Measurable.ite (measurableSet_le (hAEm _) measurable_const) measurable_const ih
          have : τE = fun w => Nat.findGreatest (fun k => AE k w ≤ n - 1) n := funext hτE
          rw [this]; exact key n
        have hXEm : Measurable XE := by
          have : XE = fun w => if AE (τE w + 1) w = n then (w (τE w + 1)).2 else 0 := funext hXE
          rw [this]
          exact hcompE (fun m w => if AE (m + 1) w = n then (w (m + 1)).2 else 0)
            (fun m => Measurable.ite (measurableSet_eq_fun (hAEm _) measurable_const)
              (measurable_pi_apply _).snd measurable_const) τE hτEm
        have hinv : ∀ w w' : ℕ → ℕ × ℝ, (∀ s, 1 ≤ s → (w s).1 = (w' s).1) →
            (∀ k, AE k w = AE k w') ∧ τE w = τE w' := by
          intro w w' hww
          have hA : ∀ k, AE k w = AE k w' := by
            intro k; rw [hAE, hAE]
            exact Finset.sum_congr rfl (fun s hs => hww s (Finset.mem_Icc.mp hs).1)
          refine ⟨hA, ?_⟩
          rw [hτE, hτE]; simp only [hA]
        have hlink : ∀ ω, (∀ k, AE k (fun s => (Z s ω, Y s ω)) = arrivalTime Z k ω) ∧
            τE (fun s => (Z s ω, Y s ω)) = lastCycle Z n ω ∧
            XE (fun s => (Z s ω, Y s ω)) = demandAtHorizon Z Y n ω := by
          intro ω
          have hA : ∀ k, AE k (fun s => (Z s ω, Y s ω)) = arrivalTime Z k ω := fun k => by rw [hAE]; rfl
          have hT : τE (fun s => (Z s ω, Y s ω)) = lastCycle Z n ω := by rw [hτE]; simp only [hA]; rfl
          refine ⟨hA, hT, ?_⟩
          rw [hXE, hT, hA]; rfl
        obtain ⟨G1, hG1⟩ : ∃ G1 : ℕ → ℕ → (ℕ → ℕ × ℝ) → ENNReal, ∀ t j w, G1 t j w =
            ENNReal.ofReal (if t ≤ τE w then sbsCycleCost h b S (w t).2 j /
              ((∑ s ∈ (Finset.Icc 1 (τE w)).erase t, (w s).2) + (w t).2 + max 1 (XE w)) else 0) :=
          ⟨_, fun _ _ _ => rfl⟩
        obtain ⟨G2, hG2⟩ : ∃ G2 : ℕ → ℕ → (ℕ → ℕ × ℝ) → ENNReal, ∀ m j w, G2 m j w =
            ENNReal.ofReal (if τE w = m ∧ AE (m + 1) w = n then sbsCycleCost h b S (w (m + 1)).2 j /
              ((∑ s ∈ Finset.Icc 1 m, (w s).2) + max 1 (w (m + 1)).2) else 0) :=
          ⟨_, fun _ _ _ => rfl⟩
        have hCm : ∀ j, Measurable (fun y : ℝ => sbsCycleCost h b S y j) := by
          intro j; unfold sbsCycleCost; fun_prop
        have hG1m : ∀ t j, Measurable (G1 t j) := by
          intro t j
          have : G1 t j = fun w => ENNReal.ofReal (if t ≤ τE w then sbsCycleCost h b S (w t).2 j /
              ((∑ s ∈ (Finset.Icc 1 (τE w)).erase t, (w s).2) + (w t).2 + max 1 (XE w)) else 0) :=
            funext (hG1 t j)
          rw [this]
          refine Measurable.ennreal_ofReal (Measurable.ite (measurableSet_le measurable_const hτEm) ?_
            measurable_const)
          refine Measurable.div ((hCm j).comp (measurable_pi_apply t).snd) ?_
          refine Measurable.add (Measurable.add ?_ (measurable_pi_apply t).snd)
            (measurable_const.max hXEm)
          exact hcompE (fun m w => ∑ s ∈ (Finset.Icc 1 m).erase t, (w s).2)
            (fun m => Finset.measurable_sum _ (fun s _ => (measurable_pi_apply s).snd)) τE hτEm
        have hG2m : ∀ m j, Measurable (G2 m j) := by
          intro m j
          have : G2 m j = fun w => ENNReal.ofReal (if τE w = m ∧ AE (m + 1) w = n then
              sbsCycleCost h b S (w (m + 1)).2 j /
              ((∑ s ∈ Finset.Icc 1 m, (w s).2) + max 1 (w (m + 1)).2) else 0) := funext (hG2 m j)
          rw [this]
          refine Measurable.ennreal_ofReal (Measurable.ite ((measurableSet_eq_fun hτEm measurable_const).inter
            (measurableSet_eq_fun (hAEm _) measurable_const)) ?_ measurable_const)
          refine Measurable.div ((hCm j).comp (measurable_pi_apply _).snd) ?_
          exact (Finset.measurable_sum _ (fun s _ => (measurable_pi_apply s).snd)).add
            (measurable_const.max (measurable_pi_apply _).snd)
        have hupd0 : ∀ (w : ℕ → ℕ × ℝ) c s, s ≠ 0 → Function.update w 0 c s = w s :=
          fun w c s hs => Function.update_of_ne hs _ _
        have hinv0 : ∀ (w : ℕ → ℕ × ℝ) c, (∀ k, AE k (Function.update w 0 c) = AE k w) ∧
            τE (Function.update w 0 c) = τE w ∧ XE (Function.update w 0 c) = XE w := by
          intro w c
          obtain ⟨hA, hT⟩ := hinv (Function.update w 0 c) w (fun s hs => by rw [hupd0 w c s (by omega)])
          refine ⟨hA, hT, ?_⟩
          rw [hXE, hXE, hT, hA, hupd0 w c _ (by omega)]
        have hG10 : ∀ t, 1 ≤ t → ∀ j w c, G1 t j (Function.update w 0 c) = G1 t j w := by
          intro t ht j w c
          obtain ⟨hA, hT, hX⟩ := hinv0 w c
          have hsum : ∑ s ∈ (Finset.Icc 1 (τE w)).erase t, (Function.update w 0 c s).2 =
              ∑ s ∈ (Finset.Icc 1 (τE w)).erase t, (w s).2 :=
            Finset.sum_congr rfl (fun s hs => by
              rw [hupd0 w c s (by simp only [Finset.mem_erase, Finset.mem_Icc] at hs; omega)])
          rw [hG1, hG1, hT, hX, hupd0 w c t (by omega), hsum]
        have hG20 : ∀ m j w c, G2 m j (Function.update w 0 c) = G2 m j w := by
          intro m j w c
          obtain ⟨hA, hT, hX⟩ := hinv0 w c
          have hsum : ∑ s ∈ Finset.Icc 1 m, (Function.update w 0 c s).2 =
              ∑ s ∈ Finset.Icc 1 m, (w s).2 :=
            Finset.sum_congr rfl (fun s hs => by
              rw [hupd0 w c s (by simp only [Finset.mem_Icc] at hs; omega)])
          rw [hG2, hG2, hT, hA, hupd0 w c _ (by omega), hsum]
        have hgood : ∀ᵐ ω ∂P, ∀ t, 1 ≤ t → Z t ω ∈ Finset.Icc 1 M.law.J ∧ 0 < Y t ω := by
          rw [ae_all_iff]
          intro t
          by_cases ht : 1 ≤ t
          · have hm : AEMeasurable (fun ω => (Z t ω, Y t ω)) P := ((hZ t).prodMk (hY t)).aemeasurable
            have hset : MeasurableSet {p : ℕ × ℝ | p.1 ∈ Finset.Icc 1 M.law.J ∧ 0 < p.2} :=
              by
                have e : {p : ℕ × ℝ | p.1 ∈ Finset.Icc 1 M.law.J ∧ 0 < p.2} =
                  Prod.fst ⁻¹' {x : ℕ | x ∈ Finset.Icc 1 M.law.J} ∩ {p : ℕ × ℝ | 0 < p.2} := rfl
                rw [e]
                exact (measurable_fst MeasurableSet.of_discrete).inter
                  (measurableSet_lt measurable_const measurable_snd)
            have h2 : ∀ᵐ p ∂(P.map (fun ω => (Z t ω, Y t ω))), p.1 ∈ Finset.Icc 1 M.law.J ∧ 0 < p.2 := by
              rw [hlaw t ht, ae_iff, ← Set.compl_ofPred]
              unfold ContinuousDemandModel.cycleLaw
              rw [Measure.coe_finsetSum, Finset.sum_apply]
              refine Finset.sum_eq_zero (fun j hj => ?_)
              rw [Measure.smul_apply, Measure.map_apply measurable_prodMk_left hset.compl,
                withDensity_apply _ (measurable_prodMk_left hset.compl)]
              have : (Prod.mk j ⁻¹' {p : ℕ × ℝ | p.1 ∈ Finset.Icc 1 M.law.J ∧ 0 < p.2}ᶜ) = Set.Iic 0 := by
                have hj' := Finset.mem_Icc.mp hj
                ext θ; simp [hj'.1, hj'.2]
              rw [this, setLIntegral_congr_fun measurableSet_Iic (fun θ hθ => M.f_eq_zero j θ hθ),
                lintegral_zero, smul_zero]
            filter_upwards [ae_of_ae_map hm h2] with ω hω
            intro _
            exact hω
          · exact Filter.Eventually.of_forall (fun ω h => absurd h ht)
        have hcomb : ∀ ω, (∀ t, 1 ≤ t → Z t ω ∈ Finset.Icc 1 M.law.J ∧ 0 < Y t ω) →
            arrivalTime Z (lastCycle Z n ω) ω ≤ n - 1 ∧ lastCycle Z n ω < n ∧
            n ≤ arrivalTime Z (lastCycle Z n ω + 1) ω ∧
            arrivalTime Z (lastCycle Z n ω + 1) ω =
              arrivalTime Z (lastCycle Z n ω) ω + Z (lastCycle Z n ω + 1) ω := by
          intro ω hω
          have hAge : ∀ t, t ≤ arrivalTime Z t ω := by
            intro t
            induction t with
            | zero => simp
            | succ t ih =>
              have e : arrivalTime Z (t+1) ω = arrivalTime Z t ω + Z (t+1) ω :=
                Finset.sum_Icc_succ_top (by omega) _
              have := (Finset.mem_Icc.mp (hω (t+1) (by omega)).1).1
              omega
          have hτ0 : arrivalTime Z (lastCycle Z n ω) ω ≤ n - 1 :=
            Nat.findGreatest_spec (P := fun t => arrivalTime Z t ω ≤ n - 1) (Nat.zero_le n)
              (by simp [arrivalTime])
          have hτn : lastCycle Z n ω < n := by
            have := hAge (lastCycle Z n ω); omega
          have hτ1 : n ≤ arrivalTime Z (lastCycle Z n ω + 1) ω := by
            have := Nat.findGreatest_is_greatest (P := fun t => arrivalTime Z t ω ≤ n - 1)
              (Nat.lt_succ_self (lastCycle Z n ω)) (by show lastCycle Z n ω + 1 ≤ n; omega)
            simp only [not_le, Nat.succ_eq_add_one] at this
            omega
          have hsplit : arrivalTime Z (lastCycle Z n ω + 1) ω =
              arrivalTime Z (lastCycle Z n ω) ω + Z (lastCycle Z n ω + 1) ω :=
            Finset.sum_Icc_succ_top (by omega) _
          exact ⟨hτ0, hτn, hτ1, hsplit⟩
        have hCnn : ∀ y j, j ∈ Finset.Icc 1 M.law.J → 0 ≤ sbsCycleCost h b S y j := by
          intro y j hj
          have hj' := Finset.mem_Icc.mp hj
          unfold sbsCycleCost
          have : 0 ≤ ∑ l ∈ Finset.Icc 1 (j - 1), S l := Finset.sum_nonneg (fun l hl => by
            have := Finset.mem_Icc.mp hl
            exact hS l (Finset.mem_Icc.mpr ⟨this.1, by omega⟩))
          have h1 := mul_nonneg hh this
          have h2 := mul_nonneg hh (le_max_right (S j - y) 0)
          have h3 := mul_nonneg hb (le_max_right (y - S j) 0)
          linarith
        have PL : ∀ ω, (∀ t, 1 ≤ t → Z t ω ∈ Finset.Icc 1 M.law.J ∧ 0 < Y t ω) →
            ENNReal.ofReal (cpugs h b S Z Y n ω) =
              (∑ t ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 M.law.J,
                (if Z t ω = j then (1:ENNReal) else 0) * G1 t j (fun s => (Z s ω, Y s ω))) +
              (∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 M.law.J,
                (if Z (m + 1) ω = j then (1:ENNReal) else 0) * G2 m j (fun s => (Z s ω, Y s ω))) +
              ENNReal.ofReal (truncatedHolding h S Z Y n ω) := by
          intro ω hω
          obtain ⟨hA, hT, hX⟩ := hlink ω
          obtain ⟨hτ0, hτn, hτ1, hsplit⟩ := hcomb ω hω
          have e1 : ∑ t ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 M.law.J,
                (if Z t ω = j then (1:ENNReal) else 0) * G1 t j (fun s => (Z s ω, Y s ω))
              = ∑ t ∈ Finset.Icc 1 (lastCycle Z n ω), ENNReal.ofReal (sbsCycleCost h b S (Y t ω) (Z t ω) /
                ((∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + max 1 (demandAtHorizon Z Y n ω))) := by
            have : ∀ t ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 M.law.J,
                (if Z t ω = j then (1:ENNReal) else 0) * G1 t j (fun s => (Z s ω, Y s ω))
                = if t ≤ lastCycle Z n ω then ENNReal.ofReal (sbsCycleCost h b S (Y t ω) (Z t ω) /
                  ((∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + max 1 (demandAtHorizon Z Y n ω)))
                  else 0 := by
              intro t ht
              have ht1 := (Finset.mem_Icc.mp ht).1
              simp only [ite_mul, one_mul, zero_mul]
              rw [Finset.sum_ite_eq, if_pos (hω t ht1).1, hG1, hT, hX]
              dsimp only
              split_ifs with htτ
              · rw [Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨ht1, htτ⟩)]
              · simp
            rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
            congr 1
            ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          have e2 : ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 M.law.J,
                (if Z (m + 1) ω = j then (1:ENNReal) else 0) * G2 m j (fun s => (Z s ω, Y s ω))
              = if arrivalTime Z (lastCycle Z n ω + 1) ω = n then
                  ENNReal.ofReal (sbsCycleCost h b S (Y (lastCycle Z n ω + 1) ω) (Z (lastCycle Z n ω + 1) ω) /
                  ((∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + max 1 (Y (lastCycle Z n ω + 1) ω)))
                else 0 := by
            simp only [ite_mul, one_mul, zero_mul]
            rw [Finset.sum_eq_single (lastCycle Z n ω)]
            · rw [Finset.sum_ite_eq, if_pos (hω (lastCycle Z n ω + 1) (by omega)).1, hG2, hT, hA]
              dsimp only
              by_cases harr : arrivalTime Z (lastCycle Z n ω + 1) ω = n
              · simp [harr]
              · simp [harr]
            · intro m _ hm
              refine Finset.sum_eq_zero (fun j _ => ?_)
              split_ifs
              · rw [hG2, hT]; simp [Ne.symm hm]
              · rfl
            · intro hn'; exact absurd (Finset.mem_range.mpr (by omega)) hn'
          rw [e1, e2]
          have hYnn : 0 ≤ ∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω :=
            Finset.sum_nonneg (fun s hs => (hω s (Finset.mem_Icc.mp hs).1).2.le)
          have hCt : ∀ t ∈ Finset.Icc 1 (lastCycle Z n ω), 0 ≤ sbsCycleCost h b S (Y t ω) (Z t ω) :=
            fun t ht => hCnn _ _ (hω t (Finset.mem_Icc.mp ht).1).1
          have hC1 : 0 ≤ sbsCycleCost h b S (Y (lastCycle Z n ω + 1) ω) (Z (lastCycle Z n ω + 1) ω) :=
            hCnn _ _ (hω _ (by omega)).1
          by_cases harr : arrivesAtHorizon Z n ω
          · have harr' : arrivalTime Z (lastCycle Z n ω + 1) ω = n := harr
            have hXn : demandAtHorizon Z Y n ω = Y (lastCycle Z n ω + 1) ω := by
              unfold demandAtHorizon; rw [if_pos harr]
            have htr : truncatedHolding h S Z Y n ω = 0 := by
              unfold truncatedHolding; rw [if_pos harr]
            unfold cpugs tailCost
            rw [if_pos harr, if_pos harr', htr, hXn, ENNReal.ofReal_zero, add_zero, add_div,
              Finset.sum_div]
            have hD : 0 < (∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) +
                max 1 (Y (lastCycle Z n ω + 1) ω) := by
              have := le_max_left 1 (Y (lastCycle Z n ω + 1) ω); linarith
            rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun t ht => div_nonneg (hCt t ht) hD.le))
              (div_nonneg hC1 hD.le), ENNReal.ofReal_sum_of_nonneg (fun t ht => div_nonneg (hCt t ht) hD.le)]
          · have harr' : ¬ arrivalTime Z (lastCycle Z n ω + 1) ω = n := harr
            have hXn : demandAtHorizon Z Y n ω = 0 := by
              unfold demandAtHorizon; rw [if_neg harr]
            unfold cpugs tailCost truncatedHolding
            rw [if_neg harr, if_neg harr', if_neg harr, hXn, add_zero, max_eq_left zero_le_one, add_div,
              Finset.sum_div]
            have hD : 0 < (∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + 1 := by linarith
            have hTnn : 0 ≤ h * ∑ l ∈ Finset.Icc 1 (n - arrivalTime Z (lastCycle Z n ω) ω), S l := by
              refine mul_nonneg hh (Finset.sum_nonneg (fun l hl => ?_))
              have hl' := Finset.mem_Icc.mp hl
              have hz := Finset.mem_Icc.mp (hω (lastCycle Z n ω + 1) (by omega)).1
              exact hS l (Finset.mem_Icc.mpr ⟨hl'.1, by omega⟩)
            rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun t ht => div_nonneg (hCt t ht) hD.le))
              (div_nonneg hTnn hD.le), ENNReal.ofReal_sum_of_nonneg (fun t ht => div_nonneg (hCt t ht) hD.le)]
        have PR : ∀ j ∈ Finset.Icc 1 M.law.J, ∀ θ : ℝ, 0 < θ → ∀ ω,
            (∀ t, 1 ≤ t → Z t ω ∈ Finset.Icc 1 M.law.J ∧ 0 < Y t ω) →
            ENNReal.ofReal
              ((∑ t ∈ Finset.Icc 1 (lastCycle Z n ω),
                (if Z t ω = j then (1 : ℝ) else 0) /
                  (((∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω) +
                      max 1 (demandAtHorizon Z Y n ω) + θ) / θ)) +
              (if arrivalTime Z (lastCycle Z n ω) ω + j = n ∧ Z (lastCycle Z n ω + 1) ω = j
                  then (1 : ℝ) else 0) * θ /
                ((∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + max 1 θ)) *
              ENNReal.ofReal (sbsCycleCost h b S θ j / θ) =
            (∑ t ∈ Finset.Icc 1 n, (if Z t ω = j then (1:ENNReal) else 0) *
                G1 t j (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ))) +
            (∑ m ∈ Finset.range (n + 1), (if Z (m + 1) ω = j then (1:ENNReal) else 0) *
                G2 m j (Function.update (fun s => (Z s ω, Y s ω)) (m + 1) (j, θ))) := by
          intro j hj θ hθ ω hω
          obtain ⟨hA, hT, hX⟩ := hlink ω
          obtain ⟨hτ0, hτn, hτ1, hsplit⟩ := hcomb ω hω
          have hupd : ∀ t, 1 ≤ t → Z t ω = j →
              (∀ k, AE k (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ)) = arrivalTime Z k ω) ∧
              τE (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ)) = lastCycle Z n ω := by
            intro t ht hzt
            obtain ⟨h1, h2⟩ := hinv (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ))
              (fun s => (Z s ω, Y s ω)) (fun s _ => by
                by_cases hs : s = t
                · subst hs; simp [hzt]
                · simp [Function.update_of_ne hs])
            exact ⟨fun k => (h1 k).trans (hA k), h2.trans hT⟩
          have e1 : ∑ t ∈ Finset.Icc 1 n, (if Z t ω = j then (1:ENNReal) else 0) *
                G1 t j (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ))
              = ∑ t ∈ Finset.Icc 1 (lastCycle Z n ω), ENNReal.ofReal (if Z t ω = j then
                  sbsCycleCost h b S θ j / ((∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω) +
                    max 1 (demandAtHorizon Z Y n ω) + θ) else 0) := by
            have : ∀ t ∈ Finset.Icc 1 n, (if Z t ω = j then (1:ENNReal) else 0) *
                G1 t j (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ))
                = if t ≤ lastCycle Z n ω then ENNReal.ofReal (if Z t ω = j then
                  sbsCycleCost h b S θ j / ((∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω) +
                    max 1 (demandAtHorizon Z Y n ω) + θ) else 0) else 0 := by
              intro t ht
              have ht1 := (Finset.mem_Icc.mp ht).1
              by_cases hzt : Z t ω = j
              · obtain ⟨hA', hT'⟩ := hupd t ht1 hzt
                rw [if_pos hzt, one_mul, hG1, hT']
                by_cases htτ : t ≤ lastCycle Z n ω
                · rw [if_pos htτ, if_pos htτ, if_pos hzt]
                  have hXu : XE (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ)) =
                      demandAtHorizon Z Y n ω := by
                    rw [hXE, hT', hA', Function.update_of_ne (by omega : lastCycle Z n ω + 1 ≠ t)]; rfl
                  have hsum : ∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t,
                      (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ) s).2 =
                      ∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω :=
                    Finset.sum_congr rfl (fun s hs => by
                      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])
                  rw [hXu, hsum, Function.update_self]
                  congr 2; ring
                · rw [if_neg htτ, if_neg htτ]
                  simp
              · rw [if_neg hzt, zero_mul]; simp [hzt]
            rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
            congr 1
            ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          have e2 : ∑ m ∈ Finset.range (n + 1), (if Z (m + 1) ω = j then (1:ENNReal) else 0) *
                G2 m j (Function.update (fun s => (Z s ω, Y s ω)) (m + 1) (j, θ))
              = ENNReal.ofReal (if arrivalTime Z (lastCycle Z n ω) ω + j = n ∧
                  Z (lastCycle Z n ω + 1) ω = j then sbsCycleCost h b S θ j /
                  ((∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + max 1 θ) else 0) := by
            rw [Finset.sum_eq_single (lastCycle Z n ω)]
            · by_cases hzt : Z (lastCycle Z n ω + 1) ω = j
              · obtain ⟨hA', hT'⟩ := hupd (lastCycle Z n ω + 1) (by omega) hzt
                have hsum : ∑ s ∈ Finset.Icc 1 (lastCycle Z n ω),
                    (Function.update (fun s => (Z s ω, Y s ω)) (lastCycle Z n ω + 1) (j, θ) s).2 =
                    ∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω :=
                  Finset.sum_congr rfl (fun s hs => by
                    rw [Function.update_of_ne (by simp only [Finset.mem_Icc] at hs; omega)])
                rw [if_pos hzt, one_mul, hG2, hT', hA', hsum, Function.update_self]
                have hiff : (lastCycle Z n ω = lastCycle Z n ω ∧ arrivalTime Z (lastCycle Z n ω + 1) ω = n)
                    ↔ (arrivalTime Z (lastCycle Z n ω) ω + j = n ∧ Z (lastCycle Z n ω + 1) ω = j) := by
                  rw [hsplit, hzt]; simp
                congr 1; exact if_congr hiff rfl rfl
              · rw [if_neg hzt, zero_mul]; simp [hzt]
            · intro m _ hm
              split_ifs with hzt
              · obtain ⟨hA', hT'⟩ := hupd (m + 1) (by omega) hzt
                rw [one_mul, hG2, hT']; simp [Ne.symm hm]
              · simp
            · intro hn'; exact absurd (Finset.mem_range.mpr (by omega)) hn'
          rw [e1, e2]
          have hXn1 : 1 ≤ max 1 (demandAtHorizon Z Y n ω) := le_max_left _ _
          have hYerase : ∀ t, 0 ≤ ∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω := fun t =>
            Finset.sum_nonneg (fun s hs =>
              (hω s (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hs)).1).2.le)
          have hYnn : 0 ≤ ∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω :=
            Finset.sum_nonneg (fun s hs => (hω s (Finset.mem_Icc.mp hs).1).2.le)
          have hCθ : 0 ≤ sbsCycleCost h b S θ j := hCnn θ j hj
          have hden : ∀ t, 0 < (∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω) +
              max 1 (demandAtHorizon Z Y n ω) + θ := fun t => by
            have := hYerase t; linarith
          have hden2 : 0 < (∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + max 1 θ := by
            have := le_max_left 1 θ; linarith
          have hXnn : 0 ≤ (∑ t ∈ Finset.Icc 1 (lastCycle Z n ω),
                (if Z t ω = j then (1 : ℝ) else 0) /
                  (((∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω) +
                      max 1 (demandAtHorizon Z Y n ω) + θ) / θ)) +
              (if arrivalTime Z (lastCycle Z n ω) ω + j = n ∧ Z (lastCycle Z n ω + 1) ω = j
                  then (1 : ℝ) else 0) * θ /
                ((∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + max 1 θ) := by
            refine add_nonneg (Finset.sum_nonneg (fun t _ => ?_)) ?_
            · refine div_nonneg (by split_ifs <;> norm_num) (div_nonneg (hden t).le hθ.le)
            · refine div_nonneg (mul_nonneg (by split_ifs <;> norm_num) hθ.le) hden2.le
          rw [← ENNReal.ofReal_mul hXnn, add_mul, Finset.sum_mul]
          have hn1 : ∀ t ∈ Finset.Icc 1 (lastCycle Z n ω), 0 ≤ (if Z t ω = j then
                  sbsCycleCost h b S θ j / ((∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω) +
                    max 1 (demandAtHorizon Z Y n ω) + θ) else 0) := fun t _ => by
            split_ifs
            · exact div_nonneg hCθ (hden t).le
            · exact le_rfl
          have hn2 : 0 ≤ (if arrivalTime Z (lastCycle Z n ω) ω + j = n ∧
                  Z (lastCycle Z n ω + 1) ω = j then sbsCycleCost h b S θ j /
                  ((∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + max 1 θ) else 0) := by
            split_ifs
            · exact div_nonneg hCθ hden2.le
            · exact le_rfl
          rw [← ENNReal.ofReal_sum_of_nonneg hn1, ← ENNReal.ofReal_add (Finset.sum_nonneg hn1) hn2]
          congr 2
          · refine Finset.sum_congr rfl (fun t _ => ?_)
            have := hden t
            split_ifs
            · field_simp
            · simp
          · split_ifs
            · field_simp
            · simp
        have hWm : Measurable (fun ω => fun s => (Z s ω, Y s ω)) :=
          measurable_pi_lambda _ (fun s => (hZ s).prodMk (hY s))
        have hind1 : ∀ t j, Measurable (fun ω => if Z t ω = j then (1:ENNReal) else 0) := fun t j =>
          Measurable.ite (measurableSet_eq_fun (hZ t) measurable_const) measurable_const measurable_const
        have hωm : ∀ G : (ℕ → ℕ × ℝ) → ENNReal, Measurable G → ∀ t j (θ : ℝ),
            Measurable (fun ω => (if Z t ω = j then (1:ENNReal) else 0) *
              G (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ))) :=
          fun G hG t j θ => (hind1 t j).mul (hG.comp (measurable_update'.comp (hWm.prodMk measurable_const)))
        have hθm : ∀ G : (ℕ → ℕ × ℝ) → ENNReal, Measurable G → ∀ t j,
            Measurable (fun θ : ℝ => M.f j θ * ∫⁻ ω, (if Z t ω = j then (1:ENNReal) else 0) *
              G (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ)) ∂P) := by
          intro G hG t j
          have hj : Measurable (fun p : Ω × ℝ => (if Z t p.1 = j then (1:ENNReal) else 0) *
              G (Function.update (fun s => (Z s p.1, Y s p.1)) t (j, p.2))) :=
            ((hind1 t j).comp measurable_fst).mul (hG.comp (measurable_update'.comp
              ((hWm.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))))
          exact (M.measurable_f j).mul hj.lintegral_prod_left'
        have hW0 : ∀ G : (ℕ → ℕ × ℝ) → ENNReal, Measurable G → ∀ t j,
            Measurable (fun ω => (if Z t ω = j then (1:ENNReal) else 0) * G (fun s => (Z s ω, Y s ω))) :=
          fun G hG t j => (hind1 t j).mul (hG.comp hWm)
        rw [lintegral_congr_ae (hgood.mono (fun ω hω => PL ω hω))]
        have hm1 : Measurable (fun ω => ∑ t ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 M.law.J,
            (if Z t ω = j then (1:ENNReal) else 0) * G1 t j (fun s => (Z s ω, Y s ω))) :=
          Finset.measurable_sum _ (fun t _ => Finset.measurable_sum _ (fun j _ => hW0 _ (hG1m t j) t j))
        have hm2 : Measurable (fun ω => ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 M.law.J,
            (if Z (m + 1) ω = j then (1:ENNReal) else 0) * G2 m j (fun s => (Z s ω, Y s ω))) :=
          Finset.measurable_sum _ (fun m _ => Finset.measurable_sum _
            (fun j _ => hW0 _ (hG2m m j) (m+1) j))
        rw [lintegral_add_left (show Measurable (fun ω =>
            (∑ t ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 M.law.J,
            (if Z t ω = j then (1:ENNReal) else 0) * G1 t j (fun s => (Z s ω, Y s ω))) +
            (∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 M.law.J,
            (if Z (m + 1) ω = j then (1:ENNReal) else 0) * G2 m j (fun s => (Z s ω, Y s ω))))
            from hm1.add hm2)]
        rw [lintegral_add_left hm1]
        rw [lintegral_finset_sum _ (fun t _ => Finset.measurable_sum _ (fun j _ => hW0 _ (hG1m t j) t j))]
        rw [lintegral_finset_sum _ (fun m _ => Finset.measurable_sum _
          (fun j _ => hW0 _ (hG2m m j) (m+1) j))]
        rw [Finset.sum_congr rfl (fun t _ => lintegral_finset_sum _ (fun j _ => hW0 _ (hG1m t j) t j))]
        rw [Finset.sum_congr rfl (fun m _ => lintegral_finset_sum _
          (fun j _ => hW0 _ (hG2m m j) (m+1) j))]
        congr 1
        have hR : ∀ j ∈ Finset.Icc 1 M.law.J, ∫⁻ θ in Set.Ioi 0,
            biasedDensity M P Z Y n j θ * ENNReal.ofReal (sbsCycleCost h b S θ j / θ) =
            (∑ t ∈ Finset.Icc 1 n, ∫⁻ ω, (if Z t ω = j then (1:ENNReal) else 0) *
              G1 t j (fun s => (Z s ω, Y s ω)) ∂P) +
            (∑ m ∈ Finset.range (n+1), ∫⁻ ω, (if Z (m+1) ω = j then (1:ENNReal) else 0) *
              G2 m j (fun s => (Z s ω, Y s ω)) ∂P) := by
          intro j hj
          rw [Finset.sum_congr rfl (fun t ht => KEY t (Finset.mem_Icc.mp ht).1 j hj (G1 t j) (hG1m t j)
              (hG10 t (Finset.mem_Icc.mp ht).1 j)),
            Finset.sum_congr rfl (fun m _ => KEY (m+1) (by omega) j hj (G2 m j) (hG2m m j) (hG20 m j))]
          have hpt : ∀ θ ∈ Set.Ioi (0:ℝ), biasedDensity M P Z Y n j θ *
              ENNReal.ofReal (sbsCycleCost h b S θ j / θ) =
              (∑ t ∈ Finset.Icc 1 n, M.f j θ * ∫⁻ ω, (if Z t ω = j then (1:ENNReal) else 0) *
                G1 t j (Function.update (fun s => (Z s ω, Y s ω)) t (j, θ)) ∂P) +
              (∑ m ∈ Finset.range (n+1), M.f j θ * ∫⁻ ω, (if Z (m+1) ω = j then (1:ENNReal) else 0) *
                G2 m j (Function.update (fun s => (Z s ω, Y s ω)) (m+1) (j, θ)) ∂P) := by
            intro θ hθ
            have hθ' : (0:ℝ) < θ := hθ
            unfold biasedDensity
            rw [mul_comm _ (M.f j θ), mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              lintegral_congr_ae (hgood.mono (fun ω hω => PR j hj θ hθ' ω hω)),
              lintegral_add_left (Finset.measurable_sum _ (fun t _ => hωm _ (hG1m t j) t j θ)),
              lintegral_finset_sum _ (fun t _ => hωm _ (hG1m t j) t j θ),
              lintegral_finset_sum _ (fun m _ => hωm _ (hG2m m j) (m+1) j θ),
              mul_add, Finset.mul_sum, Finset.mul_sum]
          rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
            lintegral_add_left (Finset.measurable_sum _ (fun t _ => hθm _ (hG1m t j) t j)),
            lintegral_finset_sum _ (fun t _ => hθm _ (hG1m t j) t j),
            lintegral_finset_sum _ (fun m _ => hθm _ (hG2m m j) (m+1) j)]
        rw [Finset.sum_congr rfl hR, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.Icc 1 n),
          Finset.sum_comm (s := Finset.range (n+1))]
