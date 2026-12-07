-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_8_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:06:37.580721+00:00
-- url     : https://prove2.me/submissions/4cbb62db-6120-4541-8f46-4e98224e3d1c

import Mathlib
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_83.hex_9d.Def_BauerleRiederMDP_PDMDP_DecisionRule
import Definitions.hex_f7.hex_d0.Def_BauerleRiederMDP_PDMDP_JumpModel
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_a6.hex_e3.Def_BauerleRiederMDP_PDMDP_StageModel
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_46.hex_b3.Def_BauerleRiederMDP_LQ_Supplement_PDIntegrabilityA

open MeasureTheory ProbabilityTheory
open BauerleRiederMDP.PDMDP

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 8.2.1** (Bäuerle & Rieder, *Markov Decision Processes with Applications to Finance*
(2011), Theorem 8.2.1, p.248, PDF 259, embedded model (8.4)–(8.5), p.247, PDF 258). For a Markov
policy `π = (f_n)` we have `V_π(x) = J_{∞(f_n)}(x)`, `x ∈ E`. Moreover, `V_∞ = J_∞`.

**Formalization Note.** The Piecewise Deterministic Markov Decision Model is the published
`PDMDP.Model` (Definition 8.1.1, `E` a Borel subset of `ℝ^d`, discount rate `β ≥ 0`, so `β = 0` is
allowed), under the Integrability Assumption (A) of p.245. `V_π` and `V_∞` are the published
`Vpi` (computed from the law of the continuous-time process) and `Vinf` (a supremum over Markov
policies). The embedded model `(E, A, D, Q′, r′)` of (8.4)–(8.5) is the published `stage`, a
substochastic model with the cemetery skipped; `J_{∞(f_n)}` is its `Jinf` along the controls
`f_n(Z′_n)` and `J_∞` the published `JumpModel.Jinf`, a supremum over all Markov policies `(f_n)`.
The control action space `U` is any measurable space. -/
theorem solution {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U : Type*}
    [MeasurableSpace U] (M : Model E U) (hA : PDIntegrabilityA M.toJumpModel) :
    (∀ (π : ℕ → DecisionRule E U) (x : E),
      M.Vpi π x = M.stage.Jinf (fun n => (π n).control) x) ∧
    M.Vinf = M.Jinf := by
      classical
      -- one-step Markov lemma for the trajectory kernel
      have GL1 : ∀ (π : ℕ → DecisionRule E U) (k : ℕ) (h : Π _ : Finset.Iic k, ℝ × E)
          (A M' : ℝ × E → ℝ × E → ENNReal), Measurable (Function.uncurry A) →
          Measurable (Function.uncurry M') → ∀ (G : (ℕ → ℝ × E) → ENNReal), Measurable G →
          ∀ (W : ℝ × E → ENNReal), Measurable W →
          (∀ h' : Π _ : Finset.Iic (k+1), ℝ × E,
            ∫⁻ ω, G ω ∂(Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step (π n)).comap
              (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
              (measurable_pi_apply _)) (k+1) h') = W (h' ⟨k+1, Finset.mem_Iic.2 le_rfl⟩)) →
          ∫⁻ ω, (A (ω k) (ω (k+1)) + M' (ω k) (ω (k+1)) * G ω) ∂(Kernel.traj (X := fun _ => ℝ × E)
              (fun n => (M.step (π n)).comap
              (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
              (measurable_pi_apply _)) k h) =
            ∫⁻ s, (A (h ⟨k, Finset.mem_Iic.2 le_rfl⟩) s + M' (h ⟨k, Finset.mem_Iic.2 le_rfl⟩) s * W s)
              ∂(M.step (π k) (h ⟨k, Finset.mem_Iic.2 le_rfl⟩)) := by
        intro π k h A M' hA hM G hG W hW hGW
        set κ := (fun n => (M.step (π n)).comap
              (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
              (measurable_pi_apply _)) with hκ
        have hGW' : ∀ h' : Π _ : Finset.Iic (k+1), ℝ × E,
            ∫⁻ ω, G ω ∂(Kernel.traj κ (k+1) h') = W (h' ⟨k+1, Finset.mem_Iic.2 le_rfl⟩) := hGW
        have hΦ : Measurable fun ω : ℕ → ℝ × E => A (ω k) (ω (k+1)) + M' (ω k) (ω (k+1)) * G ω := by
          have h1 : Measurable fun ω : ℕ → ℝ × E => (ω k, ω (k+1)) :=
            (measurable_pi_apply k).prodMk (measurable_pi_apply (k+1))
          exact (hA.comp h1).add ((hM.comp h1).mul hG)
        rw [← Kernel.traj_comp_partialTraj (Nat.le_succ k), Kernel.lintegral_comp _ _ _ hΦ]
        have inner : ∀ h' : Π _ : Finset.Iic (k+1), ℝ × E,
            ∫⁻ ω, (A (ω k) (ω (k+1)) + M' (ω k) (ω (k+1)) * G ω) ∂(Kernel.traj κ (k+1) h') =
            A (h' ⟨k, by simp⟩) (h' ⟨k+1, by simp⟩) + M' (h' ⟨k, by simp⟩) (h' ⟨k+1, by simp⟩) *
              W (h' ⟨k+1, by simp⟩) := by
          intro h'
          rw [Kernel.lintegral_traj h' hΦ]
          have e1 : ∀ ω : ℕ → ℝ × E, Function.updateFinset ω (Finset.Iic (k+1)) h' k = h' ⟨k, by simp⟩ := by
            intro ω; simp [Function.updateFinset]
          have e2 : ∀ ω : ℕ → ℝ × E, Function.updateFinset ω (Finset.Iic (k+1)) h' (k+1) = h' ⟨k+1, by simp⟩ := by
            intro ω; simp [Function.updateFinset]
          simp only [e1, e2]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul (M' _ _) (f := fun a => G (Function.updateFinset a _ h'))
              (hG.comp measurable_updateFinset_left), ← Kernel.lintegral_traj h' hG, hGW' h']
        refine (lintegral_congr fun h' => inner h').trans ?_
        have hΨ : Measurable fun a : (Π _ : Finset.Iic (k+1), ℝ × E) =>
            A (a ⟨k, by simp⟩) (a ⟨k+1, by simp⟩) + M' (a ⟨k, by simp⟩) (a ⟨k+1, by simp⟩) *
              W (a ⟨k+1, by simp⟩) := by
          have h1 : Measurable fun a : (Π _ : Finset.Iic (k+1), ℝ × E) =>
              (a ⟨k, by simp⟩, a ⟨k+1, by simp⟩) := by fun_prop
          have h2 : Measurable fun a : (Π _ : Finset.Iic (k+1), ℝ × E) => a ⟨k+1, by simp⟩ := by
            fun_prop
          exact (hA.comp h1).add ((hM.comp h1).mul (hW.comp h2))
        rw [Kernel.partialTraj_succ_self, Kernel.lintegral_map, Kernel.lintegral_prod]
        · simp only [Kernel.id_apply]
          rw [lintegral_dirac, Kernel.map_apply _ (MeasurableEquiv.measurable _), lintegral_map_equiv,
            Kernel.comap_apply]
          simp [IicProdIoc, MeasurableEquiv.piSingleton]
        all_goals first | exact measurable_IicProdIoc | exact hΨ | exact hΨ.comp measurable_IicProdIoc
      -- exponential distribution facts
      have hlam := M.lam_pos
      have hExpP : IsProbabilityMeasure (expMeasure M.lam) := isProbabilityMeasure_expMeasure hlam
      have E4 : expMeasure M.lam = volume.withDensity (exponentialPDF M.lam) := rfl
      have hpdfm : ∀ r, Measurable (exponentialPDF r) := fun r =>
        ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)
      have E1 : ∀ u : ℝ, 0 ≤ u → expMeasure M.lam (Set.Ioi u) = ENNReal.ofReal (Real.exp (-(M.lam * u))) := by
        intro u hu
        rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
          cdf_expMeasure_eq hlam, if_pos hu]
        have h1 : Real.exp (-(M.lam * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
        congr 1; ring
      have E3 : expMeasure M.lam (Set.Iic 0) = 0 := by
        rw [← ofReal_cdf, cdf_expMeasure_eq hlam, if_pos le_rfl]; simp
      have E2 : ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) ∂(expMeasure M.lam) =
          ENNReal.ofReal (M.lam / (M.lam + 1)) := by
        rw [E4, lintegral_withDensity_eq_lintegral_mul _ (hpdfm _) (by fun_prop)]
        have : ∀ s, (exponentialPDF M.lam * fun s => ENNReal.ofReal (Real.exp (-s))) s =
            ENNReal.ofReal (M.lam / (M.lam + 1)) * exponentialPDF (M.lam + 1) s := by
          intro s
          simp only [Pi.mul_apply]
          rcases lt_or_ge s 0 with hs | hs
          · simp [exponentialPDF_of_neg hs]
          · rw [exponentialPDF_of_nonneg hs, exponentialPDF_of_nonneg hs, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
            rw [← Real.exp_add]; ring_nf
        simp_rw [this]
        rw [lintegral_const_mul _ (hpdfm _), lintegral_exponentialPDF_eq_one (by linarith), mul_one]
      -- the one-sojourn reward and the embedded reward
      obtain ⟨H, hH⟩ : ∃ H : (E × U → ENNReal) → DecisionRule E U → E → ℝ → ENNReal,
          H = fun ρ f z s => ∫⁻ u in Set.Ioi 0, (if u < s then ENNReal.ofReal (Real.exp (-M.β * u)) *
            ρ (M.flow (f.control z).toRelaxed z u, f.1 (u, z)) else 0) := ⟨_, rfl⟩
      obtain ⟨R, hR⟩ : ∃ R : (E × U → ENNReal) → DecisionRule E U → E → ENNReal,
          R = fun ρ f z => ∫⁻ p, ρ p ∂(M.occupation z (f.control z).toRelaxed) := ⟨_, rfl⟩
      have hflow : ∀ f : DecisionRule E U,
          Measurable fun p : E × ℝ => M.flow (f.control p.1).toRelaxed p.1 p.2 :=
        fun f => JumpModel.measurable_flow_rule M.toJumpModel f
      have Hmeas : ∀ ρ, Measurable ρ → ∀ f, Measurable fun p : E × ℝ => H ρ f p.1 p.2 := by
        intro ρ hρ f
        rw [hH]
        simp only
        refine Measurable.lintegral_prod_right' (f := fun q : (E × ℝ) × ℝ =>
          if q.2 < q.1.2 then ENNReal.ofReal (Real.exp (-M.β * q.2)) *
            ρ (M.flow (f.control q.1.1).toRelaxed q.1.1 q.2, f.1 (q.2, q.1.1)) else 0) ?_
        refine Measurable.ite (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst)) ?_
          measurable_const
        refine (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul measurable_snd))).mul (hρ.comp ?_)
        refine ((hflow f).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk ?_
        exact f.2.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
      have OF : ∀ ρ, Measurable ρ → ∀ f z, R ρ f z = ∫⁻ t in Set.Ioi 0,
          ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) *
            ρ (M.flow (f.control z).toRelaxed z t, f.1 (t, z)) := by
        intro ρ hρ f z
        rw [hR]
        simp only [JumpModel.occupation]
        have hmap : Measurable fun p : ℝ × U => (M.flow (f.control z).toRelaxed z p.1, p.2) :=
          ((M.flow_continuous _ z).measurable.comp measurable_fst).prodMk measurable_snd
        have : IsMarkovKernel ((f.control z).toRelaxed.1) := (f.control z).toRelaxed.2
        have hd : ∀ t, ((f.control z).toRelaxed.1 t) = Measure.dirac (f.1 (t, z)) :=
          fun t => Kernel.deterministic_apply (f.control z).2 t
        rw [lintegral_map hρ hmap, Measure.lintegral_compProd
            (f := fun a : ℝ × U => ρ (M.flow (f.control z).toRelaxed z a.1, a.2)) (hρ.comp hmap),
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)]
        · apply lintegral_congr
          intro t
          simp only [Pi.mul_apply]
          congr 1
          rw [hd]
          exact lintegral_dirac' _ (hρ.comp (measurable_const.prodMk measurable_id))
        · exact (hρ.comp hmap).lintegral_kernel_prod_right'
      have S0 : ∀ f (Φ : ℝ × E → ENNReal), Measurable Φ → ∀ t0 z0,
          ∫⁻ s', Φ s' ∂(M.step f (t0, z0)) = ∫⁻ s, ∫⁻ z, Φ (t0 + s, z)
            ∂(M.Q (M.jumpPoint f ((t0, z0), s))) ∂(expMeasure M.lam) := by
        intro f Φ hΦ t0 z0
        simp only [JumpModel.step, jumpStep]
        have hm1 : Measurable fun p : (ℝ × E) × (ℝ × E) => (p.1.1 + p.2.1, p.2.2) := by fun_prop
        rw [Kernel.lintegral_map _ hm1 _ hΦ, Kernel.lintegral_prod _ _ _
            (g := fun p : (ℝ × E) × (ℝ × E) => Φ (p.1.1 + p.2.1, p.2.2)) (hΦ.comp hm1),
          Kernel.id_apply, lintegral_dirac, Kernel.lintegral_compProd _ _ _
            (f := fun p : ℝ × E => Φ (t0 + p.1, p.2)) (hΦ.comp (by fun_prop))]
        simp [Kernel.const_apply, Kernel.comap_apply]
      have C3 : ∀ ρ, Measurable ρ → ∀ (f : DecisionRule E U) (W : E → ENNReal), Measurable W →
          ∀ t0 z0, ∫⁻ s', (H ρ f z0 (s'.1 - t0) + ENNReal.ofReal (Real.exp (-M.β * (s'.1 - t0))) * W s'.2)
            ∂(M.step f (t0, z0)) = R ρ f z0 + ∫⁻ z', W z' ∂(M.stage.kern z0 (f.control z0)) := by
        intro ρ hρ f W hW t0 z0
        have hHs : Measurable fun s => H ρ f z0 s :=
          (Hmeas ρ hρ f).comp (measurable_const.prodMk measurable_id)
        have hq : Measurable fun s => ∫⁻ z, W z ∂(M.Q (M.jumpPoint f ((t0, z0), s))) :=
          (hW.lintegral_kernel).comp ((M.measurable_jumpPoint f).comp (measurable_const.prodMk measurable_id))
        rw [S0 f (fun s' : ℝ × E => H ρ f z0 (s'.1 - t0) + ENNReal.ofReal (Real.exp (-M.β * (s'.1 - t0))) * W s'.2) ((hHs.comp (measurable_fst.sub_const t0)).add
          ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul (measurable_fst.sub_const t0)))).mul (hW.comp measurable_snd))) t0 z0]
        simp only [add_sub_cancel_left]
        have inner : ∀ s, ∫⁻ z, (H ρ f z0 s + ENNReal.ofReal (Real.exp (-M.β * s)) * W z)
            ∂(M.Q (M.jumpPoint f ((t0, z0), s))) = H ρ f z0 s + ENNReal.ofReal (Real.exp (-M.β * s)) *
              ∫⁻ z, W z ∂(M.Q (M.jumpPoint f ((t0, z0), s))) := by
          intro s
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hW]
        refine (lintegral_congr fun s => inner s).trans ?_
        rw [lintegral_add_left hHs]
        congr 1
        · -- the reward part
          rw [OF ρ hρ f z0, hH]
          simp only
          have hψ : Measurable fun u => ENNReal.ofReal (Real.exp (-M.β * u)) *
              ρ (M.flow (f.control z0).toRelaxed z0 u, f.1 (u, z0)) :=
            (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
              (hρ.comp (((M.flow_continuous _ z0).measurable).prodMk
                (f.2.comp (measurable_id.prodMk measurable_const))))
          have e1 : ∀ s u : ℝ, (if u < s then ENNReal.ofReal (Real.exp (-M.β * u)) *
              ρ (M.flow (f.control z0).toRelaxed z0 u, f.1 (u, z0)) else 0) =
              (ENNReal.ofReal (Real.exp (-M.β * u)) *
              ρ (M.flow (f.control z0).toRelaxed z0 u, f.1 (u, z0))) * (Set.Ioi u).indicator 1 s := by
            intro s u
            by_cases hus : u < s
            · simp [hus, Set.indicator_of_mem (show s ∈ Set.Ioi u from hus)]
            · simp [hus, Set.indicator_of_notMem (show s ∉ Set.Ioi u from hus)]
          simp_rw [e1]
          rw [lintegral_lintegral_swap]
          · have e2 : ∀ u, ∫⁻ s, (ENNReal.ofReal (Real.exp (-M.β * u)) *
                ρ (M.flow (f.control z0).toRelaxed z0 u, f.1 (u, z0))) * (Set.Ioi u).indicator 1 s
                  ∂(expMeasure M.lam) = (ENNReal.ofReal (Real.exp (-M.β * u)) *
                ρ (M.flow (f.control z0).toRelaxed z0 u, f.1 (u, z0))) * expMeasure M.lam (Set.Ioi u) := by
              intro u
              exact (lintegral_const_mul _ (measurable_const.indicator measurableSet_Ioi)).trans
                (by congr 1; exact lintegral_indicator_one measurableSet_Ioi)
            simp_rw [e2]
            refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
            rw [E1 u (le_of_lt hu), mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← Real.exp_add]
            congr 3; ring
          · refine (Measurable.mul (hψ.comp measurable_snd) ?_).aemeasurable
            have : (fun p : ℝ × ℝ => (Set.Ioi p.2).indicator (1 : ℝ → ENNReal) p.1) =
                fun p => if p.2 < p.1 then 1 else 0 := by
              funext p; by_cases hp : p.2 < p.1
              · simp [hp, Set.indicator_of_mem (show p.1 ∈ Set.Ioi p.2 from hp)]
              · simp [hp, Set.indicator_of_notMem (show p.1 ∉ Set.Ioi p.2 from hp)]
            rw [this]
            exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
              measurable_const
        · -- the transition part
          show _ = ∫⁻ z', W z' ∂(ENNReal.ofReal M.lam • (M.occupation z0 (f.control z0).toRelaxed).bind M.Q)
          rw [lintegral_smul_measure, Measure.lintegral_bind M.Q.measurable.aemeasurable hW.aemeasurable]
          have := OF (fun p => ∫⁻ z, W z ∂ M.Q p) hW.lintegral_kernel f z0
          rw [hR] at this
          simp only at this
          rw [this, E4]
          erw [lintegral_withDensity_eq_lintegral_mul _ (hpdfm _)
            ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              (measurable_const.mul measurable_id))).mul hq)]
          have e3 : ∀ s, (exponentialPDF M.lam * fun s => ENNReal.ofReal (Real.exp (-M.β * s)) *
              ∫⁻ z, W z ∂(M.Q (M.jumpPoint f ((t0, z0), s)))) s =
              (Set.Ici 0).indicator (fun s => ENNReal.ofReal M.lam * (ENNReal.ofReal
                (Real.exp (-(M.β + M.lam) * s)) * ∫⁻ z, W z ∂(M.Q (M.jumpPoint f ((t0, z0), s))))) s := by
            intro s
            simp only [Pi.mul_apply]
            rcases lt_or_ge s 0 with hs | hs
            · simp [exponentialPDF_of_neg hs, Set.indicator_of_notMem (show s ∉ Set.Ici 0 from not_le.2 hs)]
            · rw [Set.indicator_of_mem (show s ∈ Set.Ici 0 from hs), exponentialPDF_of_nonneg hs,
                ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by linarith)]
              congr 2
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          refine (lintegral_congr fun s => e3 s).trans ?_
          rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm]
          exact lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              (measurable_const.mul measurable_id))).mul hq)
      -- the embedded n-stage values for a nonnegative reward ρ
      obtain ⟨P, hP0, hPs⟩ : ∃ P : (E × U → ENNReal) → ℕ → (ℕ → DecisionRule E U) → E → ENNReal,
          (∀ ρ f z, P ρ 0 f z = 0) ∧ (∀ ρ n f z, P ρ (n+1) f z = R ρ (f 0) z +
            ∫⁻ z', P ρ n (fun j => f (j+1)) z' ∂(M.stage.kern z ((f 0).control z))) :=
        ⟨fun ρ n => Nat.rec (motive := fun _ => (ℕ → DecisionRule E U) → E → ENNReal)
          (fun _ _ => 0) (fun n ih f z => R ρ (f 0) z +
            ∫⁻ z', ih (fun j => f (j+1)) z' ∂(M.stage.kern z ((f 0).control z))) n,
          fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      -- the path functional
      obtain ⟨F, hF⟩ : ∃ F : (E × U → ENNReal) → (ℕ → DecisionRule E U) → ℕ → ℕ → (ℕ → ℝ × E) → ENNReal,
          F = fun ρ π k n ω => ∑ i ∈ Finset.range n,
            ENNReal.ofReal (Real.exp (-M.β * ((ω (k+i)).1 - (ω k).1))) *
              H ρ (π (k+i)) (ω (k+i)).2 ((ω (k+i+1)).1 - (ω (k+i)).1) := ⟨_, rfl⟩
      have Fmeas : ∀ ρ, Measurable ρ → ∀ π k n, Measurable (F ρ π k n) := by
        intro ρ hρ π k n
        rw [hF]
        refine Finset.measurable_sum _ (fun i _ => ?_)
        refine (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
          (((measurable_pi_apply (k+i)).fst).sub (measurable_pi_apply k).fst)))).mul ?_
        exact (Hmeas ρ hρ (π (k+i))).comp ((measurable_pi_apply (k+i)).snd.prodMk
          (((measurable_pi_apply (k+i+1)).fst).sub (measurable_pi_apply (k+i)).fst))
      have Frec : ∀ ρ π k n ω, F ρ π k (n+1) ω = H ρ (π k) (ω k).2 ((ω (k+1)).1 - (ω k).1) +
          ENNReal.ofReal (Real.exp (-M.β * ((ω (k+1)).1 - (ω k).1))) * F ρ π (k+1) n ω := by
        intro ρ π k n ω
        rw [hF]
        simp only
        rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [show k + (i+1) = k + 1 + i by omega, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← Real.exp_add]
          congr 3
          ring
      have MC : ∀ ρ, Measurable ρ → ∀ (π : ℕ → DecisionRule E U) n k (h : Π _ : Finset.Iic k, ℝ × E),
          ∫⁻ ω, F ρ π k n ω ∂((Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((π) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) k h) = P ρ n (fun j => π (k + j)) (h ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 := by
        intro ρ hρ π n
        induction n with
        | zero =>
          intro k h
          rw [hP0, hF]; simp
        | succ n ih =>
          intro k h
          have hW : Measurable fun s : ℝ × E => P ρ n (fun j => π (k + 1 + j)) s.2 := by
            have : (fun s : ℝ × E => P ρ n (fun j => π (k + 1 + j)) s.2) = fun s =>
                ∫⁻ ω, F ρ π (k+1) n ω ∂((Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((π) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) (k+1) (fun _ => (0, s.2))) := by
              funext s; rw [ih]
            rw [this]
            refine ((Fmeas ρ hρ π (k+1) n).lintegral_kernel).comp ?_
            exact measurable_pi_lambda _ (fun _ => measurable_const.prodMk measurable_snd)
          refine (lintegral_congr fun ω => Frec ρ π k n ω).trans ?_
          rw [GL1 π k h (fun s s' => H ρ (π k) s.2 (s'.1 - s.1))
            (fun s s' => ENNReal.ofReal (Real.exp (-M.β * (s'.1 - s.1)))) ?_ ?_
            (F ρ π (k+1) n) (Fmeas ρ hρ π (k+1) n) _ hW (fun h' => ih (k+1) h')]
          · have := C3 ρ hρ (π k) (P ρ n (fun j => π (k + 1 + j))) (show Measurable fun z : E => P ρ n (fun j => π (k+1+j)) z from
                hW.comp (measurable_const.prodMk measurable_id : Measurable fun z : E => ((0:ℝ), z)))
              (h ⟨k, Finset.mem_Iic.2 le_rfl⟩).1 (h ⟨k, Finset.mem_Iic.2 le_rfl⟩).2
            simp only [Prod.mk.eta] at this
            rw [this, hPs]
            have e : (fun j => π (k + (j + 1))) = fun j => π (k + 1 + j) := by
              funext j; rw [show k + (j+1) = k + 1 + j by omega]
            simp only [add_zero]
            rw [e]
          · have : Measurable fun p : (ℝ × E) × (ℝ × E) => (p.1.2, p.2.1 - p.1.1) := by fun_prop
            exact (Hmeas ρ hρ (π k)).comp this
          · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
              (by fun_prop : Measurable fun p : (ℝ × E) × (ℝ × E) => p.2.1 - p.1.1)))
      -- almost sure properties of the paths
      have AS0 : ∀ (π : ℕ → DecisionRule E U) (x : E), ∀ᵐ ω ∂((Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((π) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) 0 (fun _ => ((0:ℝ), x))),
          ω 0 = ((0:ℝ), x) := by
        intro π x
        rw [ae_iff]
        have hS : MeasurableSet {ω : ℕ → ℝ × E | ¬ ω 0 = ((0:ℝ), x)} :=
          ((measurableSet_singleton _).preimage (measurable_pi_apply 0)).compl
        rw [← lintegral_indicator_one hS, Kernel.lintegral_traj _ ((measurable_one.indicator hS))]
        have : ∀ ω : ℕ → ℝ × E, Set.indicator {ω : ℕ → ℝ × E | ¬ ω 0 = ((0:ℝ), x)} 1
            (Function.updateFinset ω (Finset.Iic 0) (fun _ => ((0:ℝ), x))) = (0 : ENNReal) := by
          intro ω
          apply Set.indicator_of_notMem
          simp [Function.updateFinset]
        simp_rw [this]
        simp
      have AS1 : ∀ (π : ℕ → DecisionRule E U) (x : E), ∀ᵐ ω ∂((Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((π) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) 0 (fun _ => ((0:ℝ), x))),
          ∀ j, (ω j).1 < (ω (j+1)).1 := by
        intro π x
        rw [ae_all_iff]
        intro j
        rw [ae_iff]
        simp only [not_lt]
        have hS : MeasurableSet {ω : ℕ → ℝ × E | (ω (j+1)).1 ≤ (ω j).1} :=
          measurableSet_le (measurable_pi_apply (j+1)).fst (measurable_pi_apply j).fst
        rw [← lintegral_indicator_one hS, ← Kernel.traj_comp_partialTraj (Nat.zero_le j),
          Kernel.lintegral_comp _ _ _ (measurable_one.indicator hS)]
        have inner : ∀ h : Π _ : Finset.Iic j, ℝ × E,
            ∫⁻ ω, Set.indicator {ω : ℕ → ℝ × E | (ω (j+1)).1 ≤ (ω j).1} 1 ω ∂((Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((π) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) j h) = 0 := by
          intro h
          have hA : Measurable (Function.uncurry fun (s s' : ℝ × E) =>
              if s'.1 ≤ s.1 then (1 : ENNReal) else 0) :=
            Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const
          have := GL1 π j h (fun s s' => if s'.1 ≤ s.1 then (1 : ENNReal) else 0) (fun _ _ => 0) hA
            measurable_const (fun _ => 0) measurable_const (fun _ => 0) measurable_const
            (fun h' => by simp)
          simp only [zero_mul, add_zero] at this
          have e : ∀ ω : ℕ → ℝ × E, Set.indicator {ω : ℕ → ℝ × E | (ω (j+1)).1 ≤ (ω j).1} 1 ω =
              if (ω (j+1)).1 ≤ (ω j).1 then (1 : ENNReal) else 0 := by
            intro ω; by_cases hω : (ω (j+1)).1 ≤ (ω j).1 <;> simp [hω]
          simp_rw [e]
          rw [this]
          have := S0 (π j) (fun s' : ℝ × E => if s'.1 ≤ (h ⟨j, Finset.mem_Iic.2 le_rfl⟩).1 then (1 : ENNReal) else 0)
            (Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const measurable_const)
            (h ⟨j, Finset.mem_Iic.2 le_rfl⟩).1 (h ⟨j, Finset.mem_Iic.2 le_rfl⟩).2
          simp only [Prod.mk.eta] at this
          rw [this]
          simp only [add_le_iff_nonpos_right, lintegral_const, measure_univ, mul_one]
          have e2 : ∀ s : ℝ, (if s ≤ 0 then (1 : ENNReal) else 0) = (Set.Iic 0).indicator 1 s := by
            intro s; by_cases hs : s ≤ 0 <;> simp [hs]
          simp_rw [e2]
          rw [lintegral_indicator_one measurableSet_Iic, E3]
        simp_rw [inner]
        simp
      have AS2 : ∀ (π : ℕ → DecisionRule E U) (x : E), ∀ᵐ ω ∂((Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((π) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) 0 (fun _ => ((0:ℝ), x))),
          ∀ C : ℝ, ∃ n, C < (ω n).1 := by
        intro π x
        set c : ENNReal := ENNReal.ofReal (M.lam / (M.lam + 1)) with hc
        have hc1 : c < 1 := by
          rw [hc, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((div_lt_one (by linarith)).2 (by linarith))
        have hD : ∀ n k (h : Π _ : Finset.Iic k, ℝ × E),
            ∫⁻ ω, ENNReal.ofReal (Real.exp (-((ω (k+n)).1 - (ω k).1))) ∂((Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((π) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) k h) = c ^ n := by
          intro n
          induction n with
          | zero => intro k h; simp
          | succ n ih =>
            intro k h
            have e : ∀ ω : ℕ → ℝ × E, ENNReal.ofReal (Real.exp (-((ω (k+(n+1))).1 - (ω k).1))) =
                (fun _ _ => (0 : ENNReal)) (ω k) (ω (k+1)) +
                (fun (s s' : ℝ × E) => ENNReal.ofReal (Real.exp (-(s'.1 - s.1)))) (ω k) (ω (k+1)) *
                  ENNReal.ofReal (Real.exp (-((ω (k+1+n)).1 - (ω (k+1)).1))) := by
              intro ω
              simp only [zero_add]
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
                show k + (n+1) = k + 1 + n by omega]
              congr 2; ring
            refine (lintegral_congr e).trans ?_
            rw [GL1 π k h (fun _ _ => (0 : ENNReal))
              (fun (s s' : ℝ × E) => ENNReal.ofReal (Real.exp (-(s'.1 - s.1)))) measurable_const ?_
              (fun ω : ℕ → ℝ × E => ENNReal.ofReal (Real.exp (-((ω (k+1+n)).1 - (ω (k+1)).1)))) ?_
              (fun _ => c ^ n) measurable_const (fun h' => ih (k+1) h')]
            · have := S0 (π k) (fun s' : ℝ × E => 0 + ENNReal.ofReal (Real.exp
                (-(s'.1 - (h ⟨k, Finset.mem_Iic.2 le_rfl⟩).1))) * c ^ n) (by fun_prop)
                (h ⟨k, Finset.mem_Iic.2 le_rfl⟩).1 (h ⟨k, Finset.mem_Iic.2 le_rfl⟩).2
              simp only [Prod.mk.eta] at this
              rw [this]
              simp only [zero_add, add_sub_cancel_left, lintegral_const, measure_univ, mul_one]
              rw [lintegral_mul_const _ (by fun_prop), E2, pow_succ, mul_comm]
            · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                (by fun_prop : Measurable fun p : (ℝ × E) × (ℝ × E) => -(p.2.1 - p.1.1)))
            · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                (by fun_prop : Measurable fun ω : ℕ → ℝ × E => -((ω (k+1+n)).1 - (ω (k+1)).1)))
        have hmeasD : ∀ n, Measurable fun ω : ℕ → ℝ × E =>
            ENNReal.ofReal (Real.exp (-((ω (0+n)).1 - (ω 0).1))) := fun n =>
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                (by fun_prop : Measurable fun ω : ℕ → ℝ × E => -((ω (0+n)).1 - (ω 0).1)))
        have hint : ∫⁻ ω, ⨅ n, ENNReal.ofReal (Real.exp (-((ω (0+n)).1 - (ω 0).1)))
            ∂((Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((π) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) 0 (fun _ => ((0:ℝ), x))) = 0 := by
          apply le_antisymm _ zero_le
          apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc1)
          intro n
          rw [← hD n 0]
          exact lintegral_mono (fun ω => iInf_le _ n)
        rw [lintegral_eq_zero_iff (Measurable.iInf hmeasD)] at hint
        filter_upwards [hint] with ω hω
        intro C
        have hpos : (0 : ENNReal) < ENNReal.ofReal (Real.exp (-(C - (ω 0).1))) :=
          ENNReal.ofReal_pos.2 (Real.exp_pos _)
        have : (⨅ n, ENNReal.ofReal (Real.exp (-((ω (0+n)).1 - (ω 0).1)))) <
            ENNReal.ofReal (Real.exp (-(C - (ω 0).1))) := by
          have := hω; simp only [Pi.zero_apply] at this; rw [this]; exact hpos
        obtain ⟨n, hn⟩ := iInf_lt_iff.1 this
        refine ⟨n, ?_⟩
        rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp, zero_add] at hn
        linarith
      -- the pathwise decomposition of the time integral into sojourns
      have PW : ∀ ρ, Measurable ρ → ∀ (π : ℕ → DecisionRule E U) (ω : ℕ → ℝ × E), (ω 0).1 = 0 →
          (∀ j, (ω j).1 < (ω (j+1)).1) → (∀ C : ℝ, ∃ n, C < (ω n).1) →
          ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-M.β * t)) * ρ (M.X π ω t, M.control π ω t) =
          ∑' j, ENNReal.ofReal (Real.exp (-M.β * ((ω j).1 - (ω 0).1))) *
            H ρ (π j) (ω j).2 ((ω (j+1)).1 - (ω j).1) := by
        intro ρ hρ π ω h0 hinc hunb
        have hT : StrictMono fun j => (ω j).1 := strictMono_nat_of_lt_succ hinc
        have hJ : ∀ j t, t ∈ Set.Ico (ω j).1 (ω (j+1)).1 → jumpIndex ω t = j := by
          intro j t ht
          have : {n | (ω n).1 ≤ t} = Set.Iic j := by
            ext n
            simp only [Set.mem_setOf_eq, Set.mem_Iic]
            constructor
            · intro hn
              by_contra hnj
              have := hT.monotone (show j + 1 ≤ n by omega)
              linarith [ht.2]
            · intro hn
              exact (hT.monotone hn).trans ht.1
          unfold jumpIndex
          rw [this, csSup_Iic]
        have hU : Set.Ici (0:ℝ) = ⋃ j, Set.Ico (ω j).1 (ω (j+1)).1 := by
          ext t
          simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
          constructor
          · intro ht
            have hex : ∃ n, t < (ω n).1 := hunb t
            let m := Nat.find hex
            have hm : t < (ω m).1 := Nat.find_spec hex
            have hm0 : m ≠ 0 := by
              intro h; rw [h, h0] at hm; linarith
            obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
            refine ⟨j, ?_, by rw [← hj]; exact hm⟩
            have := Nat.find_min hex (show j < m by omega)
            linarith
          · rintro ⟨j, hj1, _⟩
            have := hT.monotone (Nat.zero_le j)
            linarith
        have hdisj : Pairwise (Function.onFun Disjoint fun j => Set.Ico (ω j).1 (ω (j+1)).1) := by
          intro i j hij
          exact Set.disjoint_left.2 (fun t h1 h2 => hij ((hJ i t h1).symm.trans (hJ j t h2)))
        rw [setLIntegral_congr Ioi_ae_eq_Ici, hU, lintegral_iUnion (fun j => measurableSet_Ico) hdisj]
        congr 1
        funext j
        set a := (ω j).1
        set b := (ω (j+1)).1
        set z := (ω j).2
        set ψ : ℝ → ENNReal := fun u => ENNReal.ofReal (Real.exp (-M.β * u)) *
          ρ (M.flow ((π j).control z).toRelaxed z u, (π j).1 (u, z)) with hψ
        have step1 : ∀ t ∈ Set.Ico a b, ENNReal.ofReal (Real.exp (-M.β * t)) *
            ρ (M.X π ω t, M.control π ω t) = ENNReal.ofReal (Real.exp (-M.β * (a - (ω 0).1))) * ψ (t - a) := by
          intro t ht
          have hj := hJ j t ht
          simp only [JumpModel.X, JumpModel.control, hj, hψ, h0, sub_zero]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
          congr 3; ring
        rw [setLIntegral_congr_fun measurableSet_Ico step1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [hH]
        simp only
        rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ioi]
        have e1 : ∀ t, (Set.Ico a b).indicator (fun t => ψ (t - a)) t =
            (Set.Ico 0 (b - a)).indicator ψ (t - a) := by
          intro t
          by_cases ht : t ∈ Set.Ico a b
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem]
            simp only [Set.mem_Ico] at ht ⊢; constructor <;> linarith
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
            simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at ht ⊢
            rcases ht with ht | ht
            · left; linarith
            · right; linarith
        rw [lintegral_congr e1, lintegral_sub_right_eq_self (fun u => (Set.Ico 0 (b - a)).indicator ψ u) a,
          lintegral_indicator measurableSet_Ico, setLIntegral_congr Ioo_ae_eq_Ico.symm,
          ← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro u
        by_cases hu : u ∈ Set.Ioo 0 (b - a)
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show u ∈ Set.Ioi 0 from hu.1), if_pos hu.2]
        · rw [Set.indicator_of_notMem hu]
          by_cases hu0 : u ∈ Set.Ioi 0
          · rw [Set.indicator_of_mem hu0, if_neg]
            intro h; exact hu ⟨hu0, h⟩
          · rw [Set.indicator_of_notMem hu0]
      -- extended-real bookkeeping
      have EA : ∀ a b c d : ENNReal, a ≠ ⊤ → c ≠ ⊤ →
          ((a : EReal) - b) + ((c : EReal) - d) = ((a + c : ENNReal) : EReal) - ((b + d : ENNReal) : EReal) := by
        intro a b c d ha hc
        rcases eq_or_ne b ⊤ with hb | hb
        · subst hb; simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.bot_add]
        rcases eq_or_ne d ⊤ with hd | hd
        · subst hd; simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.add_bot]
        lift a to NNReal using ha
        lift b to NNReal using hb
        lift c to NNReal using hc
        lift d to NNReal using hd
        simp only [← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real]
        rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub]
        congr 1; push_cast; ring
      have PT : ∀ P N : ENNReal, P ≠ ⊤ → (((P : EReal) - N) ⊔ 0).toENNReal = P - N ∧
          ((-((P : EReal) - N)) ⊔ 0).toENNReal = N - P := by
        intro P N hP
        rcases eq_or_ne N ⊤ with hN | hN
        · subst hN; simp [EReal.coe_ennreal_top, EReal.sub_top, hP]
        lift P to NNReal using hP
        lift N to NNReal using hN
        simp only [EReal.coe_nnreal_eq_coe_real]
        have key : ∀ r : ℝ, ((r : EReal) ⊔ 0).toENNReal = ENNReal.ofReal r := by
          intro r; rcases le_total 0 r with h | h
          · rw [max_eq_left (EReal.coe_nonneg.2 h), EReal.toENNReal_of_ne_top (EReal.coe_ne_top r),
              EReal.toReal_coe]
          · rw [max_eq_right (EReal.coe_nonpos.2 h)]; simp [ENNReal.ofReal_of_nonpos h]
        rw [← EReal.coe_sub, ← EReal.coe_neg, key, key]
        constructor
        · rw [ENNReal.ofReal_sub _ (NNReal.coe_nonneg N)]
          simp
        · rw [neg_sub, ENNReal.ofReal_sub _ (NNReal.coe_nonneg P)]
          simp
      have SUB : ∀ x y m : ENNReal, x + m ≠ ⊤ →
          ((x + m : ENNReal) : EReal) - ((y + m : ENNReal) : EReal) = (x : EReal) - y := by
        intro x y m hxm
        have hx : x ≠ ⊤ := fun h => hxm (by simp [h])
        have hm : m ≠ ⊤ := fun h => hxm (by simp [h])
        rcases eq_or_ne y ⊤ with hy | hy
        · subst hy; simp [EReal.coe_ennreal_top, EReal.sub_top]
        lift x to NNReal using hx
        lift y to NNReal using hy
        lift m to NNReal using hm
        simp only [← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real]
        rw [← EReal.coe_sub, ← EReal.coe_sub]
        congr 1; push_cast; ring
      have EL : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (P N : α → ENNReal), AEMeasurable P μ →
          AEMeasurable N μ → ∫⁻ a, P a ∂μ ≠ ⊤ →
          MDPFinance.PDMDP.erealIntegral μ (fun a => (P a : EReal) - N a) =
            ((∫⁻ a, P a ∂μ : ENNReal) : EReal) - ((∫⁻ a, N a ∂μ : ENNReal) : EReal) := by
        intro α _ μ P N hP hN hfin
        have hPfin : ∀ᵐ a ∂μ, P a ≠ ⊤ := ae_lt_top' hP hfin |>.mono fun a h => h.ne
        unfold MDPFinance.PDMDP.erealIntegral
        rw [lintegral_congr_ae (hPfin.mono fun a ha => (PT (P a) (N a) ha).1),
          lintegral_congr_ae (hPfin.mono fun a ha => (PT (P a) (N a) ha).2)]
        have h1 : ∫⁻ a, P a ∂μ = ∫⁻ a, (P a - N a) ∂μ + ∫⁻ a, min (P a) (N a) ∂μ := by
          rw [← lintegral_add_right' _ (hP.min hN)]
          congr 1; funext a; exact (tsub_add_min).symm
        have h2 : ∫⁻ a, N a ∂μ = ∫⁻ a, (N a - P a) ∂μ + ∫⁻ a, min (P a) (N a) ∂μ := by
          rw [← lintegral_add_right' _ (hP.min hN)]
          congr 1; funext a; rw [min_comm]; exact (tsub_add_min).symm
        have hfin' := hfin
        rw [h1] at hfin'
        rw [h1, h2, SUB _ _ _ hfin']
        rfl
      have KEY : ∀ r : ℝ, ((r : EReal) ⊔ 0).toENNReal = ENNReal.ofReal r := by
        intro r; rcases le_total 0 r with h | h
        · rw [max_eq_left (EReal.coe_nonneg.2 h), EReal.toENNReal_of_ne_top (EReal.coe_ne_top r),
            EReal.toReal_coe]
        · rw [max_eq_right (EReal.coe_nonpos.2 h)]; simp [ENNReal.ofReal_of_nonpos h]
      have KEYn : ∀ r : ℝ, ((-(r : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-r) := by
        intro r; rw [← EReal.coe_neg, KEY]
      have hrp : Measurable fun p : E × U => ENNReal.ofReal (M.r p) :=
        ENNReal.measurable_ofReal.comp M.r_measurable
      have hrn : Measurable fun p : E × U => ENNReal.ofReal (-(M.r p)) :=
        ENNReal.measurable_ofReal.comp M.r_measurable.neg
      -- monotone convergence along the sojourns
      have LIM : ∀ ρ, Measurable ρ → ∀ (π : ℕ → DecisionRule E U) (x : E),
          Filter.Tendsto (fun n => P ρ n π x) Filter.atTop (nhds (∫⁻ ω, (∫⁻ t in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-M.β * t)) * ρ (M.X π ω t, M.control π ω t)) ∂(M.law π x))) ∧
          (∀ n, P ρ n π x ≤ ∫⁻ ω, (∫⁻ t in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-M.β * t)) * ρ (M.X π ω t, M.control π ω t)) ∂(M.law π x)) ∧
          AEMeasurable (fun ω => ∫⁻ t in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-M.β * t)) * ρ (M.X π ω t, M.control π ω t)) (M.law π x) := by
        intro ρ hρ π x
        have hlaw : M.law π x = (Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((π) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) 0 (fun _ => ((0:ℝ), x)) := rfl
        have hPn : ∀ n, P ρ n π x = ∫⁻ ω, F ρ π 0 n ω ∂(M.law π x) := by
          intro n
          rw [hlaw, MC ρ hρ π n 0]
          congr 1
          funext j; simp
        have hae : ∀ᵐ ω ∂(M.law π x), (∫⁻ t in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-M.β * t)) * ρ (M.X π ω t, M.control π ω t)) = ⨆ n, F ρ π 0 n ω := by
          rw [hlaw]
          filter_upwards [AS0 π x, AS1 π x, AS2 π x] with ω h0 h1 h2
          rw [PW ρ hρ π ω (by rw [h0]) h1 h2, ENNReal.tsum_eq_iSup_nat, hF]
          simp only [zero_add]
        have hmono : Monotone fun n => F ρ π 0 n := by
          intro m n hmn ω
          rw [hF]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
        have hint : ∫⁻ ω, (∫⁻ t in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-M.β * t)) * ρ (M.X π ω t, M.control π ω t)) ∂(M.law π x) =
            ⨆ n, P ρ n π x := by
          rw [lintegral_congr_ae hae, lintegral_iSup (fun n => Fmeas ρ hρ π 0 n) hmono]
          simp_rw [hPn]
        refine ⟨?_, ?_, ?_⟩
        · rw [hint]
          apply tendsto_atTop_iSup
          intro m n hmn
          show P ρ m π x ≤ P ρ n π x
          rw [hPn, hPn]
          exact lintegral_mono (hmono hmn)
        · intro n; rw [hint]; exact le_iSup (fun n => P ρ n π x) n
        · exact (Measurable.iSup (fun n => Fmeas ρ hρ π 0 n)).aemeasurable.congr (hae.mono fun ω h => h.symm)
      -- finiteness from the Integrability Assumption (A)
      have FIN : ∀ (π : ℕ → DecisionRule E U) (x : E), ∫⁻ ω, (∫⁻ t in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-M.β * t)) * ENNReal.ofReal (M.r (M.X π ω t, M.control π ω t)))
              ∂(M.law π x) ≠ ⊤ := by
        intro π x
        have h := lt_of_le_of_lt (le_iSup (fun π : ℕ → DecisionRule E U =>
          MDPFinance.PDMDP.erealIntegral (M.law π x) fun ω =>
            MDPFinance.PDMDP.erealIntegral (volume.restrict (Set.Ioi (0 : ℝ))) fun t =>
              ((Real.exp (-M.β * t) * max (M.r (M.X π ω t, M.control π ω t)) 0 : ℝ) : EReal)) π) (hA x)
        have inner : ∀ ω, (MDPFinance.PDMDP.erealIntegral (volume.restrict (Set.Ioi (0 : ℝ))) fun t =>
              ((Real.exp (-M.β * t) * max (M.r (M.X π ω t, M.control π ω t)) 0 : ℝ) : EReal)) =
            ((∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-M.β * t)) *
              ENNReal.ofReal (M.r (M.X π ω t, M.control π ω t)) : ENNReal) : EReal) := by
          intro ω
          unfold MDPFinance.PDMDP.erealIntegral
          simp only [KEY, KEYn]
          have e1 : ∀ t, ENNReal.ofReal (-(Real.exp (-M.β * t) * max (M.r (M.X π ω t, M.control π ω t)) 0)) = 0 :=
            fun t => ENNReal.ofReal_of_nonpos (by
              have := mul_nonneg (Real.exp_pos (-M.β * t)).le (le_max_right (M.r (M.X π ω t, M.control π ω t)) 0)
              linarith)
          have e2 : ∀ t, ENNReal.ofReal (Real.exp (-M.β * t) * max (M.r (M.X π ω t, M.control π ω t)) 0) =
              ENNReal.ofReal (Real.exp (-M.β * t)) * ENNReal.ofReal (M.r (M.X π ω t, M.control π ω t)) := by
            intro t
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 1
            rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
          simp only [e1, e2, lintegral_zero, EReal.coe_ennreal_zero, neg_zero, add_zero]
        simp only [inner] at h
        unfold MDPFinance.PDMDP.erealIntegral at h
        have e3 : ∀ a : ENNReal, (((a : EReal)) ⊔ 0).toENNReal = a := fun a => by
          rw [max_eq_left (EReal.coe_ennreal_nonneg a), EReal.toENNReal_coe]
        have e4 : ∀ a : ENNReal, ((-(a : EReal)) ⊔ 0).toENNReal = 0 := fun a => by
          rw [max_eq_right (by simpa using EReal.coe_ennreal_nonneg a)]; simp
        simp only [e3, e4, lintegral_zero, EReal.coe_ennreal_zero, neg_zero, add_zero] at h
        exact fun htop => by rw [htop] at h; simp at h
      have hPmeas : ∀ ρ, Measurable ρ → ∀ n (f : ℕ → DecisionRule E U), Measurable (P ρ n f) := by
        intro ρ hρ n f
        have : P ρ n f = fun z => ∫⁻ ω, F ρ f 0 n ω ∂((Kernel.traj (X := fun _ => ℝ × E) (fun n => (M.step ((f) n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))) 0 (fun _ => ((0:ℝ), z))) := by
          funext z
          rw [MC ρ hρ f n 0]
          congr 1
          funext j; simp
        rw [this]
        exact ((Fmeas ρ hρ f 0 n).lintegral_kernel).comp
          (measurable_pi_lambda _ (fun _ => measurable_const.prodMk measurable_id))
      have hPfin : ∀ n f z, P (fun p => ENNReal.ofReal (M.r p)) n f z ≠ ⊤ := by
        intro n f z htop
        have h1 := (LIM _ hrp f z).2.1 n
        rw [htop, top_le_iff] at h1
        exact FIN f z h1
      have JID : ∀ n (f : ℕ → DecisionRule E U) z, M.stage.J n (fun j => (f j).control) z =
          ((P (fun p => ENNReal.ofReal (M.r p)) n f z : ENNReal) : EReal) -
            ((P (fun p => ENNReal.ofReal (-(M.r p))) n f z : ENNReal) : EReal) := by
        intro n
        induction n with
        | zero => intro f z; simp [StageModel.J, hP0]
        | succ n ih =>
          intro f z
          show M.stage.rew z ((f 0).control z) + MDPFinance.PDMDP.erealIntegral
            (M.stage.kern z ((f 0).control z)) (M.stage.J n fun j => (f (j+1)).control) = _
          have ih' : (M.stage.J n fun j => (f (j+1)).control) = fun z' =>
              ((P (fun p => ENNReal.ofReal (M.r p)) n (fun j => f (j+1)) z' : ENNReal) : EReal) -
                ((P (fun p => ENNReal.ofReal (-(M.r p))) n (fun j => f (j+1)) z' : ENNReal) : EReal) :=
            funext fun z' => ih (fun j => f (j+1)) z'
          rw [ih']
          have hrew : M.stage.rew z ((f 0).control z) =
              ((R (fun p => ENNReal.ofReal (M.r p)) (f 0) z : ENNReal) : EReal) -
                ((R (fun p => ENNReal.ofReal (-(M.r p))) (f 0) z : ENNReal) : EReal) := by
            show MDPFinance.PDMDP.erealIntegral _ _ = _
            unfold MDPFinance.PDMDP.erealIntegral
            rw [hR]
            simp only [KEY, KEYn]
            rfl
          have hle := hPfin (n+1) f z
          rw [hPs] at hle
          have hfa : R (fun p => ENNReal.ofReal (M.r p)) (f 0) z ≠ ⊤ := fun h => hle (by rw [h, top_add])
          have hfc : ∫⁻ z', P (fun p => ENNReal.ofReal (M.r p)) n (fun j => f (j+1)) z'
              ∂(M.stage.kern z ((f 0).control z)) ≠ ⊤ := fun h => hle (by rw [h, add_top])
          rw [hrew, EL _ _ _ (hPmeas _ hrp n _).aemeasurable (hPmeas _ hrn n _).aemeasurable hfc,
            EA _ _ _ _ hfa hfc, hPs, hPs]
      have MAIN : ∀ (π : ℕ → DecisionRule E U) (x : E),
          M.Vpi π x = M.stage.Jinf (fun n => (π n).control) x := by
        intro π x
        obtain ⟨hlimp, -, hmp⟩ := LIM _ hrp π x
        obtain ⟨hlimn, -, hmn⟩ := LIM _ hrn π x
        beta_reduce at hlimp hmp hlimn hmn
        have hfin := FIN π x
        have hJ : M.stage.Jinf (fun n => (π n).control) x =
            ((∫⁻ ω, (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-M.β * t)) *
              ENNReal.ofReal (M.r (M.X π ω t, M.control π ω t))) ∂(M.law π x) : ENNReal) : EReal) -
            ((∫⁻ ω, (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-M.β * t)) *
              ENNReal.ofReal (-(M.r (M.X π ω t, M.control π ω t)))) ∂(M.law π x) : ENNReal) : EReal) := by
          unfold StageModel.Jinf
          simp only [JID]
          apply Filter.Tendsto.limsup_eq
          have h1 := (continuous_coe_ennreal_ereal.tendsto _).comp hlimp
          have h2 := (continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp hlimn)
          have h3 := (EReal.continuousAt_add (Or.inl (by
            simpa using hfin)) (Or.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp (h1.prodMk_nhds h2)
          exact h3
        rw [hJ]
        have inner : ∀ ω, (MDPFinance.PDMDP.erealIntegral (volume.restrict (Set.Ioi (0 : ℝ))) fun t =>
              ((Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t) : ℝ) : EReal)) =
            ((∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-M.β * t)) *
              ENNReal.ofReal (M.r (M.X π ω t, M.control π ω t)) : ENNReal) : EReal) -
            ((∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-M.β * t)) *
              ENNReal.ofReal (-(M.r (M.X π ω t, M.control π ω t))) : ENNReal) : EReal) := by
          intro ω
          unfold MDPFinance.PDMDP.erealIntegral
          simp only [KEY, KEYn]
          have e1 : ∀ t, ENNReal.ofReal (Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t)) =
              ENNReal.ofReal (Real.exp (-M.β * t)) * ENNReal.ofReal (M.r (M.X π ω t, M.control π ω t)) :=
            fun t => ENNReal.ofReal_mul (Real.exp_pos _).le
          have e2 : ∀ t, ENNReal.ofReal (-(Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t))) =
              ENNReal.ofReal (Real.exp (-M.β * t)) * ENNReal.ofReal (-(M.r (M.X π ω t, M.control π ω t))) := by
            intro t; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
          simp only [e1, e2]
          rfl
        show MDPFinance.PDMDP.erealIntegral (M.law π x) (fun ω =>
          MDPFinance.PDMDP.erealIntegral (volume.restrict (Set.Ioi (0 : ℝ))) fun t =>
              ((Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t) : ℝ) : EReal)) = _
        simp only [inner]
        exact EL _ _ _ hmp hmn hfin
      refine ⟨MAIN, ?_⟩
      unfold JumpModel.Vinf JumpModel.Jinf
      funext x
      exact iSup_congr fun π => MAIN π x
