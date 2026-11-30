-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem62
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:25.864219+00:00
-- url     : https://prove2.me/submissions/c6a30b4d-e120-40af-a51a-90a4c343f53c

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 6.2 (p. 882), discounted case: for any sequence of Markov plans `πʲ` and `ε > 0`
there is a Markov plan `π*` with `I(π*) > supⱼ I(πʲ) − ε` at every state. The negative case is
the published `NegativeDP.OptEq.theorem62`. -/
theorem solution (P : Problem S A) (πs : ℕ → MarkovPlan S A) (ε : ℝ) (hε : 0 < ε) :
    ∃ πstar : MarkovPlan S A, ∀ s,
      (⨆ j, I P (πs j).toPlan s) - ε < I P πstar.toPlan s := by
        classical
        obtain ⟨ρ, rfl⟩ : ∃ ρ : ℕ → ℕ → {g : S → A // Measurable g}, ρ = πs := ⟨πs, rfl⟩
        have hprob : ∀ (τ : Plan (S := S) (A := A)) (s : S) (k : ℕ),
            IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P τ s k) := by
          intro τ s k
          induction k with
          | zero =>
            simp only [DiscountedDP.Stationary.historyLaw]
            exact Measure.dirac.isProbabilityMeasure
          | succ k ih =>
            have := τ.κ_markov k
            have := P.q_markov
            have : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P k) := by
              unfold DiscountedDP.Stationary.nextKernel; infer_instance
            simp only [DiscountedDP.Stationary.historyLaw]
            apply Measure.isProbabilityMeasure_map
            apply Measurable.aemeasurable
            fun_prop
        obtain ⟨C, hC⟩ := P.r_bounded
        have hβ0 : 0 ≤ P.β := P.β_nonneg
        have hβ1 : P.β < 1 := P.β_lt_one
        have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (Classical.arbitrary _))
        have := P.q_markov
        have hrm : Measurable P.r := P.r_measurable
        have hnext : ∀ n (y : Hist S A n × A),
            DiscountedDP.Stationary.nextKernel P n y = P.q (y.1.2, y.2) := by
          intro n y
          simp only [DiscountedDP.Stationary.nextKernel, Kernel.comp_deterministic_eq_comap,
            Kernel.comap_apply]
        obtain ⟨K, hKapp, hKm⟩ : ∃ K : {g : S → A // Measurable g} → Kernel S S,
            (∀ f s, K f s = P.q (s, f.1 s)) ∧ (∀ f, IsMarkovKernel (K f)) :=
          ⟨fun f => P.q.comap (fun s => (s, f.1 s)) (measurable_id.prodMk f.2), fun _ _ => rfl,
            fun f => by infer_instance⟩
        obtain ⟨Φ, hΦ0, hΦs⟩ : ∃ Φ : (ℕ → {g : S → A // Measurable g}) → ℕ → Kernel S S,
            (∀ g, Φ g 0 = Kernel.id) ∧ (∀ g k, Φ g (k+1) = K (g k) ∘ₖ Φ g k) :=
          ⟨fun g k => Nat.rec Kernel.id (fun k Φk => K (g k) ∘ₖ Φk) k, fun _ => rfl, fun _ _ => rfl⟩
        have hΦm : ∀ g k, IsMarkovKernel (Φ g k) := by
          intro g k
          induction k with
          | zero => rw [hΦ0]; infer_instance
          | succ k ih => rw [hΦs]; have := hKm (g k); infer_instance
        have hsndm : ∀ n, Measurable (fun h : Hist S A n => h.2) := fun n => measurable_snd
        have hsnd : ∀ (g : ℕ → {g : S → A // Measurable g}) s k,
            (DiscountedDP.Stationary.historyLaw P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k).map (fun h : Hist S A k => h.2) = Φ g k s := by
          intro g s k
          induction k with
          | zero =>
            simp only [DiscountedDP.Stationary.historyLaw, hΦ0, Kernel.id_apply]
            exact Measure.map_dirac' measurable_snd _
          | succ k ih =>
            have := hprob (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k
            have := hKm (g k)
            have hκ := (DiscountedDP.Stationary.MarkovPlan.toPlan g).κ_markov k
            have : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P k) := by
              unfold DiscountedDP.Stationary.nextKernel; infer_instance
            ext B hB
            have e1 : ∫⁻ b, K (g k) b B ∂(Measure.map (fun h : Hist S A k => h.2)
                (DiscountedDP.Stationary.historyLaw P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k)) =
                ∫⁻ h, K (g k) h.2 B ∂(DiscountedDP.Stationary.historyLaw P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k) :=
              lintegral_map (Kernel.measurable_coe (K (g k)) hB) (hsndm k)
            rw [hΦs, Kernel.comp_apply' _ _ _ hB, ← ih, e1]
            have happ' : Measurable (fun x : (Hist S A k × A) × S =>
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => S × A)
                  (Fin.last k)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2)) := by fun_prop
            have happ : Measurable (fun x : (Hist S A k × A) × S =>
                (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => S × A)
                  (Fin.last k)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2) : Hist S A (k+1))) := happ'
            have hH : DiscountedDP.Stationary.historyLaw P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s (k+1) =
                Measure.map (fun x : (Hist S A k × A) × S =>
                (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => S × A)
                  (Fin.last k)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2) : Hist S A (k+1)))
                  (DiscountedDP.Stationary.stageLaw P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k) := rfl
            rw [Measure.map_apply (hsndm (k+1)) hB, hH]
            refine (Measure.map_apply happ (hsndm (k+1) hB)).trans ?_
            show DiscountedDP.Stationary.stageLaw P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k
              ((fun x : (Hist S A k × A) × S => x.2) ⁻¹' B) = _
            simp only [DiscountedDP.Stationary.stageLaw]
            rw [Measure.compProd_apply (measurable_snd hB)]
            show ∫⁻ a, DiscountedDP.Stationary.nextKernel P k a B ∂_ = _
            rw [Measure.lintegral_compProd (Kernel.measurable_coe _ hB)]
            refine lintegral_congr fun h => ?_
            rw [show (DiscountedDP.Stationary.MarkovPlan.toPlan g).κ k = Kernel.deterministic (fun h : Hist S A k => (g k).1 h.2)
                ((g k).2.comp (hsndm k)) from rfl]
            refine (Kernel.lintegral_deterministic' _
              ((Kernel.measurable_coe _ hB).comp measurable_prodMk_left)).trans ?_
            exact (congrArg (fun μ : Measure S => μ B) (hnext k (h, (g k).1 h.2))).trans
              (congrArg (fun μ : Measure S => μ B) (hKapp (g k) h.2)).symm
        obtain ⟨R, hR⟩ : ∃ R : {g : S → A // Measurable g} → S → ℝ,
            ∀ f x, R f x = ∫ t, P.r (x, f.1 x, t) ∂P.q (x, f.1 x) := ⟨_, fun _ _ => rfl⟩
        have hGm : StronglyMeasurable (fun y : S × A => ∫ t, P.r (y.1, y.2, t) ∂P.q y) :=
          StronglyMeasurable.integral_kernel_prod_right' (κ := P.q)
            (f := fun z : (S × A) × S => P.r (z.1.1, z.1.2, z.2)) (hrm.comp (by fun_prop)).stronglyMeasurable
        have hGb : ∀ y : S × A, |∫ t, P.r (y.1, y.2, t) ∂P.q y| ≤ C := by
          intro y
          have h1 := norm_integral_le_of_norm_le_const (μ := P.q y)
            (f := fun t => P.r (y.1, y.2, t)) (C := C)
            (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC _))
          simpa [Real.norm_eq_abs] using h1
        have hRm : ∀ f, Measurable (R f) := by
          intro f
          have : R f = fun x => (fun y : S × A => ∫ t, P.r (y.1, y.2, t) ∂P.q y) (x, f.1 x) := by
            funext x; rw [hR]
          rw [this]
          exact hGm.measurable.comp (measurable_id.prodMk f.2)
        have hRb : ∀ f x, |R f x| ≤ C := fun f x => by rw [hR]; exact hGb (x, f.1 x)
        have hstage : ∀ (g : ℕ → {g : S → A // Measurable g}) s k,
            DiscountedDP.Stationary.stageReward P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k = ∫ x, R (g k) x ∂(Φ g k s) := by
          intro g s k
          have := hprob (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k
          have hκ := (DiscountedDP.Stationary.MarkovPlan.toPlan g).κ_markov k
          have : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P k) := by
            unfold DiscountedDP.Stationary.nextKernel; infer_instance
          have hpm : Measurable (fun x : (Hist S A k × A) × S => (x.1.1.2, x.1.2, x.2)) :=
            ((hsndm k).comp (measurable_fst.comp measurable_fst)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
          have hint : Integrable (fun x : (Hist S A k × A) × S => P.r (x.1.1.2, x.1.2, x.2))
              ((DiscountedDP.Stationary.historyLaw P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k ⊗ₘ (DiscountedDP.Stationary.MarkovPlan.toPlan g).κ k) ⊗ₘ
                DiscountedDP.Stationary.nextKernel P k) :=
            Integrable.of_bound (hrm.comp hpm).aestronglyMeasurable C
              (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC _))
          have hq1 : Measurable (fun y : Hist S A k × A => (y.1.2, y.2)) :=
            ((hsndm k).comp measurable_fst).prodMk measurable_snd
          have hint2 : Integrable (fun y : Hist S A k × A =>
              (fun y : S × A => ∫ t, P.r (y.1, y.2, t) ∂P.q y) (y.1.2, y.2))
              (DiscountedDP.Stationary.historyLaw P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k ⊗ₘ (DiscountedDP.Stationary.MarkovPlan.toPlan g).κ k) :=
            Integrable.of_bound (hGm.measurable.comp hq1).aestronglyMeasurable C
              (Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hGb _))
          show ∫ x, P.r (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k = _
          refine (Measure.integral_compProd hint).trans ?_
          refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans
            ((Measure.integral_compProd hint2).trans ?_)
          · exact congrArg (fun μ : Measure S => ∫ t, P.r (y.1.2, y.2, t) ∂μ) (hnext k y)
          rw [← hsnd g s k]
          refine Eq.trans ?_ (integral_map (hsndm k).aemeasurable (hRm (g k)).aestronglyMeasurable).symm
          refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
          show ∫ a, (fun y : S × A => ∫ t, P.r (y.1, y.2, t) ∂P.q y) (h.2, a)
            ∂(Kernel.deterministic (fun h : Hist S A k => (g k).1 h.2) ((g k).2.comp (hsndm k)) h) = _
          rw [Kernel.deterministic_apply, integral_dirac]
          exact (hR (g k) h.2).symm
        have hintb : ∀ (μ : Measure S), IsProbabilityMeasure μ → ∀ (f : S → ℝ) (B : ℝ),
            Measurable f → (∀ x, |f x| ≤ B) → Integrable f μ := by
          intro μ hμ f B hf hfB
          exact Integrable.of_bound hf.aestronglyMeasurable B
            (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hfB x))
        have hΦshift : ∀ (g : ℕ → {g : S → A // Measurable g}) k,
            Φ g (k+1) = Φ (fun i => g (i+1)) k ∘ₖ K (g 0) := by
          intro g k
          induction k with
          | zero => rw [hΦs, hΦ0, hΦ0, Kernel.comp_id, Kernel.id_comp]
          | succ k ih => rw [hΦs, ih, hΦs, Kernel.comp_assoc]
        have hIR : ∀ (g : ℕ → {g : S → A // Measurable g}) k s, |∫ x, R (g k) x ∂(Φ g k s)| ≤ C := by
          intro g k s
          have := hΦm g k
          have h1 := norm_integral_le_of_norm_le_const (μ := Φ g k s)
            (f := fun x => R (g k) x) (C := C)
            (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hRb _ x))
          simpa [Real.norm_eq_abs] using h1
        have hIRm : ∀ (g : ℕ → {g : S → A // Measurable g}) k, Measurable (fun s => ∫ x, R (g k) x ∂(Φ g k s)) := by
          intro g k
          have := hΦm g k
          exact (StronglyMeasurable.integral_kernel_prod_right' (κ := Φ g k)
            (f := fun p : S × S => R (g k) p.2) ((hRm _).comp measurable_snd).stronglyMeasurable).measurable
        obtain ⟨J, hJ⟩ : ∃ J : (ℕ → {g : S → A // Measurable g}) → ℕ → S → ℝ, ∀ g N s,
            J g N s = ∑ k ∈ Finset.range N, P.β ^ k * ∫ x, R (g k) x ∂(Φ g k s) :=
          ⟨_, fun _ _ _ => rfl⟩
        have hJm : ∀ g N, Measurable (J g N) := by
          intro g N
          have : J g N = fun s => ∑ k ∈ Finset.range N, P.β ^ k * ∫ x, R (g k) x ∂(Φ g k s) :=
            funext (hJ g N)
          rw [this]
          exact Finset.measurable_sum _ fun k _ => (hIRm g k).const_mul _
        have hJb : ∀ g N s, |J g N s| ≤ N * C := by
          intro g N s
          rw [hJ]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ k ∈ Finset.range N, |P.β ^ k * ∫ x, R (g k) x ∂(Φ g k s)|
              ≤ ∑ k ∈ Finset.range N, C := Finset.sum_le_sum fun k _ => by
                rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 k)]
                exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hβ0 hβ1.le)).trans
                  (hIR g k s)
            _ = N * C := by simp
        have hJrec : ∀ (g : ℕ → {g : S → A // Measurable g}) N s,
            J g (N+1) s = T P (g 0) (J (fun i => g (i+1)) N) s := by
          intro g N s
          have := hKm (g 0)
          have e : ∀ k, ∫ x, R (g (k+1)) x ∂(Φ g (k+1) s) =
              ∫ y, (∫ x, R (g (k+1)) x ∂(Φ (fun i => g (i+1)) k y)) ∂(K (g 0) s) := by
            intro k
            rw [hΦshift]
            have := hΦm g (k+1)
            rw [hΦshift] at this
            exact Kernel.integral_comp (hintb _ inferInstance _ C (hRm _) (hRb _))
          have hint3 : ∀ k ∈ Finset.range N, Integrable (fun y => P.β ^ k *
              ∫ x, R (g (k+1)) x ∂(Φ (fun i => g (i+1)) k y)) (K (g 0) s) := fun k _ =>
            (hintb _ inferInstance _ C (hIRm (fun i => g (i+1)) k) (hIR (fun i => g (i+1)) k)).const_mul _
          have hJs : (fun y => J (fun i => g (i+1)) N y) = fun y => ∑ k ∈ Finset.range N, P.β ^ k *
              ∫ x, R (g (k+1)) x ∂(Φ (fun i => g (i+1)) k y) := funext fun y => hJ _ N y
          have hTe : T P (g 0) (J (fun i => g (i+1)) N) s = R (g 0) s +
              P.β * ∫ y, J (fun i => g (i+1)) N y ∂(K (g 0) s) := by
            unfold DiscountedDP.Stationary.T
            rw [integral_add, integral_const_mul, hR, hKapp]
            · exact hintb _ (by rw [← hKapp]; infer_instance) _ C (hrm.comp (by fun_prop)) (fun _ => hC _)
            · exact (hintb _ (by rw [← hKapp]; infer_instance) _ _ (hJm _ N) (hJb _ N)).const_mul _
          rw [hTe, hJs, integral_finsetSum _ hint3, hJ, Finset.sum_range_succ', Finset.mul_sum]
          simp only [pow_zero, one_mul, hΦ0, Kernel.id_apply, integral_dirac, e, integral_const_mul]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        have hTle : ∀ (f : {g : S → A // Measurable g}) (u v : S → ℝ) (c Bu Bv : ℝ) s,
            Measurable u → Measurable v → (∀ x, |u x| ≤ Bu) → (∀ x, |v x| ≤ Bv) →
            (∀ x, v x - c ≤ u x) → T P f v s - P.β * c ≤ T P f u s := by
          intro f u v c Bu Bv s hu hv hub hvb hle
          unfold DiscountedDP.Stationary.T
          have hpr : IsProbabilityMeasure (P.q (s, f.1 s)) := inferInstance
          have hri : Integrable (fun s' => P.r (s, f.1 s, s')) (P.q (s, f.1 s)) :=
            hintb _ hpr _ C (hrm.comp (by fun_prop)) (fun _ => hC _)
          have h1 : Integrable (fun s' => P.r (s, f.1 s, s') + P.β * u s') (P.q (s, f.1 s)) :=
            hri.add ((hintb _ hpr u Bu hu hub).const_mul P.β)
          have h2 : Integrable (fun s' => P.r (s, f.1 s, s') + P.β * v s') (P.q (s, f.1 s)) :=
            hri.add ((hintb _ hpr v Bv hv hvb).const_mul P.β)
          have e : (∫ s', P.r (s, f.1 s, s') + P.β * v s' ∂P.q (s, f.1 s)) - P.β * c =
              ∫ s', (P.r (s, f.1 s, s') + P.β * v s' - P.β * c) ∂P.q (s, f.1 s) := by
            rw [integral_sub h2 (integrable_const _), integral_const]
            simp
          rw [e]
          refine integral_mono (h2.sub (integrable_const _)) h1 (fun x => ?_)
          have := hle x
          have := mul_le_mul_of_nonneg_left this hβ0
          simp only
          nlinarith
        have hgeom : Summable (fun k : ℕ => P.β ^ k) := summable_geometric_of_lt_one hβ0 hβ1
        have hIJ : ∀ (g : ℕ → {g : S → A // Measurable g}) N s,
            |I P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s - J g N s| ≤
              C * P.β ^ N * (1 - P.β)⁻¹ := by
          intro g N s
          have hb : ∀ k, |DiscountedDP.Stationary.stageReward P
              (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k| ≤ C := fun k => by
            rw [hstage]; exact hIR g k s
          set F : ℕ → ℝ := fun k => P.β ^ k * DiscountedDP.Stationary.stageReward P
            (DiscountedDP.Stationary.MarkovPlan.toPlan g) s k with hF
          have hFs : Summable F := by
            refine Summable.of_norm_bounded (g := fun k => C * P.β ^ k) (hgeom.mul_left C) ?_
            intro k
            simp only [hF]
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg hβ0, mul_comm]
            exact mul_le_mul_of_nonneg_right (hb k) (pow_nonneg hβ0 k)
          have hJF : J g N s = ∑ k ∈ Finset.range N, F k := by
            rw [hJ]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hF]
            rw [hstage]
          have hIF : I P (DiscountedDP.Stationary.MarkovPlan.toPlan g) s = ∑' k, F k := rfl
          rw [hIF, hJF, ← hFs.sum_add_tsum_nat_add N, add_sub_cancel_left]
          have hFs' : Summable (fun k => F (k + N)) := (summable_nat_add_iff N).mpr hFs
          have hG : Summable (fun k => C * P.β ^ N * P.β ^ k) := hgeom.mul_left _
          have habs : ∀ k, |F (k+N)| ≤ C * P.β ^ N * P.β ^ k := by
            intro k
            simp only [hF]
            rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 _)]
            calc _ ≤ P.β ^ (k+N) * C := by gcongr; exact hb _
              _ = C * P.β ^ N * P.β ^ k := by rw [pow_add]; ring
          have hup : ∑' k, F (k+N) ≤ ∑' k, C * P.β ^ N * P.β ^ k :=
            hFs'.tsum_le_tsum (fun k => (le_abs_self _).trans (habs k)) hG
          have hlo : ∑' k, -(C * P.β ^ N * P.β ^ k) ≤ ∑' k, F (k+N) :=
            hG.neg.tsum_le_tsum (fun k => by have := habs k; rw [abs_le] at this; linarith) hFs'
          rw [tsum_neg, tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1] at hlo
          rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1] at hup
          exact abs_le.mpr ⟨by linarith, hup⟩
        have htail : ∃ N : ℕ, C * P.β ^ N * (1 - P.β)⁻¹ < ε / 4 := by
          have h1 : 0 < 1 - P.β := by linarith
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
            (show 0 < ε / 4 * (1 - P.β) / (C + 1) by positivity) hβ1
          refine ⟨N, ?_⟩
          rw [lt_div_iff₀ (by linarith)] at hN
          have e : C * P.β ^ N * (1 - P.β)⁻¹ = (C * P.β ^ N) / (1 - P.β) := by ring
          rw [e, div_lt_iff₀ h1]
          nlinarith [pow_nonneg hβ0 N]
        obtain ⟨N, hN⟩ := htail
        set δ : ℝ := ε / (4 * (N + 1)) with hδ
        have hδ0 : 0 < δ := by positivity
        have hNδ : (N : ℝ) * δ < ε / 4 := by
          rw [hδ]
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          rw [show (N : ℝ) * (ε / (4 * (N + 1))) = ε / 4 * (N / (N + 1)) by field_simp]
          have : (N : ℝ) / (N + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
          nlinarith
        have hbdd : ∀ n m s, BddAbove (Set.range fun j => J (fun i => ρ j (i + n)) m s) :=
          fun n m s => ⟨m * C, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hJb _ _ _)⟩
        have hWm : ∀ n, Measurable (fun s => ⨆ j, J (fun i => ρ j (i + n)) (N - n) s) :=
          fun n => Measurable.iSup (fun j => hJm _ _)
        have hex : ∀ n s, ∃ j, (⨆ j, J (fun i => ρ j (i + n)) (N - n) s) - δ <
            J (fun i => ρ j (i + n)) (N - n) s := fun n s => exists_lt_of_lt_ciSup (by linarith)
        obtain ⟨h, hh⟩ : ∃ h : ℕ → {g : S → A // Measurable g},
            ∀ n s, (h n).1 s = (ρ (Nat.find (hex n s)) n).1 s :=
          ⟨fun n => ⟨fun s => (ρ (Nat.find (hex n s)) n).1 s,
            Measurable.find (f := fun j s => (ρ j n).1 s) (fun j => (ρ j n).2)
              (fun j => measurableSet_lt ((hWm n).sub_const δ) (hJm _ _)) (hex n)⟩,
            fun _ _ => rfl⟩
        have key : ∀ m n, n + m = N → ∀ s,
            (⨆ j, J (fun i => ρ j (i + n)) m s) - m * δ ≤ J (fun i => h (i + n)) m s := by
          intro m
          induction m with
          | zero => intro n _ s; simp [hJ]
          | succ m ih =>
            intro n hnm s
            have hj := Nat.find_spec (hex n s)
            set j := Nat.find (hex n s) with hjdef
            rw [show N - n = m + 1 by omega] at hj
            have ih' := ih (n+1) (by omega)
            have e1 : ∀ g : ℕ → {g : S → A // Measurable g},
                (fun i => (fun i => g (i + n)) (i + 1)) = fun i => g (i + (n + 1)) :=
              fun g => funext fun i => by simp only; rw [show i + 1 + n = i + (n+1) by omega]
            have hA := hJrec (fun i => h (i + n)) m s
            have hB := hJrec (fun i => ρ j (i + n)) m s
            rw [e1] at hA hB
            have hTh : T P ((fun i => h (i + n)) 0) (J (fun i => h (i + (n + 1))) m) s =
                T P ((fun i => ρ j (i + n)) 0) (J (fun i => h (i + (n + 1))) m) s := by
              simp only [Nat.zero_add]
              unfold DiscountedDP.Stationary.T
              rw [hh n s]
            have hcmp := hTle ((fun i => ρ j (i + n)) 0) (J (fun i => h (i + (n + 1))) m)
              (J (fun i => ρ j (i + (n + 1))) m) (m * δ) (m * C) (m * C) s (hJm _ _) (hJm _ _)
              (hJb _ _) (hJb _ _) (fun x => by
                have := ih' x
                have := le_ciSup (hbdd (n+1) m x) j
                linarith)
            have hβm : P.β * (m * δ) ≤ m * δ := mul_le_of_le_one_left (by positivity) hβ1.le
            have hsup : (⨆ j, J (fun i => ρ j (i + n)) (m + 1) s) - δ <
                J (fun i => ρ j (i + n)) (m + 1) s := hj
            push_cast
            rw [hA]
            linarith
        refine ⟨h, fun s => ?_⟩
        have hk := key N 0 (by simp) s
        simp only [add_zero, Nat.cast_id] at hk
        have hI1 := hIJ h N s
        rw [abs_le] at hI1
        have hsupI : (⨆ j, I P (DiscountedDP.Stationary.MarkovPlan.toPlan (ρ j)) s) ≤
            I P (DiscountedDP.Stationary.MarkovPlan.toPlan h) s + 3 * ε / 4 := by
          refine ciSup_le fun j => ?_
          have hI2 := hIJ (ρ j) N s
          rw [abs_le] at hI2
          have := le_ciSup (hbdd 0 N s) j
          simp only [add_zero] at this
          linarith
        linarith
