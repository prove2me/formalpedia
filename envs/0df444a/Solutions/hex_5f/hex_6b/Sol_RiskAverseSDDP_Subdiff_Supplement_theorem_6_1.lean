-- Prove2me | solution 1 for RiskAverseSDDP.Subdiff.Supplement.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:00.854704+00:00
-- url     : https://prove2.me/submissions/acd3e1d6-98e9-43f6-9fd7-2bc42149050d

import Mathlib
import Definitions.hex_db.hex_cd.Def_RiskAverseSDDP_Convergence_Basic
import Definitions.hex_59.hex_17.Def_RiskAverseSDDP_Subdiff_Supplement_TreeModel
import Definitions.hex_c5.hex_3f.Def_RiskAverseSDDP_Subdiff_Supplement_Algorithm3
open Filter Topology MeasureTheory ProbabilityTheory

open RiskAverseSDDP
open RiskAverseSDDP.Subdiff
open RiskAverseSDDP.Subdiff.Supplement

open RiskAverseSDDP.Convergence

/-- Full Theorem 6.1, with independence of whole sampled scenarios as its introductory
prose requires, correcting its constant selected-leaf indicator notation. -/
theorem solution {T n q p : ℕ} {V : ℕ → Type*} [∀ s, Fintype (V s)]
    [∀ s, MeasurableSpace (V s)] [∀ s, MeasurableSingletonClass (V s)]
    (D : TreeModel T n q p V) (hT : 1 ≤ T) (hS : D.Standing) (ε : ℝ) (hH2 : D.H2 ε)
    (R : TreeRules D) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → D.Path) (hSample : D.Sampling hT P ξ)
    (r : Ω → TreeRunData n V) (hr : ∀ ω, D.IsRun3 R (fun k => ξ k ω) (r ω)) :
    ∀ᵐ ω ∂P,
      (∀ s, s < T → ∀ ν : V s,
        Tendsto (fun k => (r ω).Qm k s ν ((r ω).hist D k s ν) - D.Q s ν ((r ω).hist D k s ν))
          atTop (𝓝 0)) ∧
      Tendsto (fun k => D.stageVal 0 D.first ((r ω).Qm k 0 D.first) (Hist.empty n))
        atTop (𝓝 D.Q1) ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        MapClusterPt y atTop (fun k => (r ω).x k 0 D.first) → D.IsFirstStageOptimal y) := by
          -- Step 1: cuts are valid lower bounds of the true recourse functions.
          have hvalid : ∀ ω k s (ν : V s) z, s < T → (r ω).Qm k s ν z ≤ D.Q s ν z := by
            intro ω
            have hr := hr ω
            generalize r ω = r at hr ⊢
            generalize (fun k => ξ k ω) = ys at hr
            classical
            obtain ⟨h1, h2, h3, h4⟩ := hr
            have hQlast : ∀ s, s + 1 = T → ∀ (ν : V s), D.Q s ν = fun _ => 0 := by
              intro s hs ν
              unfold TreeModel.Q
              have : T - (s + 1) = 0 := by omega
              rw [this]; rfl
            have hQrec : ∀ s, s + 1 < T → ∀ (ν : V s), D.Q s ν =
                fun z => D.rho s ν (fun m => D.stageVal (s + 1) m.val (D.Q (s + 1) m.val) z) := by
              intro s hs ν
              unfold TreeModel.Q
              have : T - (s + 1) = (T - (s + 1 + 1)) + 1 := by omega
              rw [this]; rfl
            have hsvmono : ∀ s (m : V s) (W W' : Hist n (s + 1) → EReal) x, (∀ z, W z ≤ W' z) →
                D.stageVal s m W x ≤ D.stageVal s m W' x := by
              intro s m W W' x hW
              unfold TreeModel.stageVal
              exact iInf₂_mono fun y _ => add_le_add le_rfl (hW _)
            have hsumcoe : ∀ {ι : Type _} (S : Finset ι) (A : ι → EReal) (b : ι → ℝ),
                ∑ i ∈ S, A i + ((∑ i ∈ S, b i : ℝ) : EReal) = ∑ i ∈ S, (A i + (b i : EReal)) := by
              intro ι S A b
              induction S using Finset.induction_on with
              | empty => simp
              | insert a S ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ← ih]
                ac_rfl
            have hkey : ∀ s (ν : V s) (a : D.Child s ν → ℝ) (Z Z' : D.Child s ν → EReal)
                (π : D.Child s ν → Hist n (s + 1)) (xt z : Hist n (s + 1)),
                (∀ m, 0 ≤ a m * D.Φ s ν m) →
                (∀ m, Z m + ((inner ℝ (π m) (z - xt) : ℝ) : EReal) ≤ Z' m) →
                D.wsum s ν a Z + ((inner ℝ (∑ m, (a m * D.Φ s ν m) • π m) (z - xt) : ℝ) : EReal) ≤
                  D.wsum s ν a Z' := by
              intro s ν a Z Z' π xt z hc hZ
              unfold TreeModel.wsum
              simp only [sum_inner, real_inner_smul_left]
              rw [hsumcoe]
              refine Finset.sum_le_sum fun m _ => ?_
              rw [EReal.coe_mul (a m * D.Φ s ν m),
                ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (hc m))
                (EReal.coe_ne_top _)]
              exact mul_le_mul_of_nonneg_left (hZ m) (EReal.coe_nonneg.mpr (hc m))
            intro k
            induction k with
            | zero =>
              intro s ν z hs
              by_cases hl : s + 1 = T
              · rw [(h2 0 s hl ν).1, hQlast s hl ν]
              · rw [h1 s (by omega) ν]; exact bot_le
            | succ k ih =>
              intro s ν z hs
              by_cases hl : s + 1 = T
              · rw [(h2 (k + 1) s hl ν).1, hQlast s hl ν]
              have hs' : s + 1 < T := by omega
              obtain ⟨hcase, hQ⟩ := h4 k s hs' ν
              rw [hQ]
              refine max_le (ih s ν z hs) ?_
              simp only at hcase
              split_ifs at hcase with hν
              · obtain ⟨hpk, hwmax, hπ, hθ, hβ⟩ := hcase
                rw [hθ, hβ, hQrec s hs' ν]
                have hcnn : ∀ m, 0 ≤ (R.pRule s ν (fun m => D.stageVal (s + 1) (↑m) (r.Qm k (s + 1) ↑m)
                    (r.hist D (k + 1) s ν)) m * D.Φ s ν m) := fun m =>
                  mul_nonneg ((((hS s hs' ν).2.2.2.2.2) _ hpk).1 m) ((hS s hs' ν).2.1 m).le
                refine le_trans ?_ (le_iSup₂_of_le _ hpk le_rfl)
                refine hkey _ _ _ _ _ _ _ _ hcnn ?_
                intro m
                exact (hπ m z).trans (hsvmono _ _ _ _ _ (fun w => ih (s + 1) m.val w hs'))
              · obtain ⟨hθ, -, hβ⟩ := hcase
                rw [hθ]
                exact (hβ z).trans (ih s ν z hs)
          -- Monotonicity of the approximations in the iteration counter.
          have hmono : ∀ ω k s (ν : V s) z, s < T → (r ω).Qm k s ν z ≤ (r ω).Qm (k + 1) s ν z := by
            intro ω k s ν z hs
            obtain ⟨h1, h2, h3, h4⟩ := hr ω
            by_cases hl : s + 1 = T
            · rw [(h2 k s hl ν).1, (h2 (k + 1) s hl ν).1]
            · rw [(h4 k s (by omega) ν).2]
              exact le_max_left _ _
          have hsnoc : ∀ s, Continuous (fun pr : Hist n s × EuclideanSpace ℝ (Fin n) => pr.1.snoc pr.2) := by
            intro s
            unfold Hist.snoc
            refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Fin.snoc_last]; exact continuous_snd
            · simp only [Fin.snoc_castSucc]
              exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst
          have hcmul : ∀ s (c : ℝ), 0 ≤ c → ∀ Z : Hist n s → EReal, LowerSemicontinuous Z → (∀ x, Z x ≠ ⊥) →
              LowerSemicontinuous (fun x => (c : EReal) * Z x) ∧ ∀ x, (c : EReal) * Z x ≠ ⊥ := by
            intro s c hc Z hZ hZb
            rcases hc.eq_or_lt with h0 | hpos
            · subst h0; simp only [EReal.coe_zero, zero_mul]
              exact ⟨lowerSemicontinuous_const, fun _ => EReal.zero_ne_bot⟩
            refine ⟨?_, fun x => ?_⟩
            · have hcont : Continuous (fun z : EReal => (c : EReal) * z) := by
                rw [continuous_iff_continuousAt]
                intro z
                have := EReal.continuousAt_mul (p := ((c : EReal), z))
                  (Or.inl (show (c : EReal) ≠ 0 by exact_mod_cast hpos.ne'))
                  (Or.inl (show (c : EReal) ≠ 0 by exact_mod_cast hpos.ne'))
                  (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))
                exact this.comp (continuous_const.prodMk continuous_id).continuousAt
              exact hcont.comp_lowerSemicontinuous hZ
                (fun a b hab => mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hc))
            · rw [Ne, EReal.mul_eq_bot]
              have := hZb x
              have h1 : (c : EReal) ≠ ⊥ := EReal.coe_ne_bot c
              have h2 : (c : EReal) ≠ ⊤ := EReal.coe_ne_top c
              have h3 : ¬ ((c : EReal) < 0) := not_lt.mpr (EReal.coe_nonneg.mpr hc)
              tauto
          have hsum : ∀ s (ν : V s) (G : D.Child s ν → Hist n (s + 1) → EReal),
              (∀ m, LowerSemicontinuous (G m)) → (∀ m x, G m x ≠ ⊥) → ∀ S : Finset (D.Child s ν),
              LowerSemicontinuous (fun x => ∑ m ∈ S, G m x) ∧ ∀ x, ∑ m ∈ S, G m x ≠ ⊥ := by
            intro s ν G hG hGb S
            classical
            induction S using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; exact ⟨lowerSemicontinuous_const, fun _ => EReal.zero_ne_bot⟩
            | insert a S ha ih =>
              simp only [Finset.sum_insert ha]
              refine ⟨(hG a).add' ih.1 fun x => EReal.continuousAt_add (Or.inr (ih.2 x)) (Or.inl (hGb a x)),
                fun x => EReal.add_ne_bot_iff.mpr ⟨hGb a x, ih.2 x⟩⟩
          have hfeasC : ∀ s (ν : V s), s < T →
              IsClosed {pr : Hist n s × EuclideanSpace ℝ (Fin n) | pr.2 ∈ D.feas s ν pr.1} := by
            intro s ν hs
            obtain ⟨hX, hν⟩ := hH2.2 s hs
            obtain ⟨-, hg, -⟩ := hν ν
            have hcont : Continuous (fun pr : Hist n s × EuclideanSpace ℝ (Fin n) =>
                ∑ τ : Fin (s + 2), D.A s ν τ
                  (Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin n)) D.x0
                    (fun i => (pr.1.snoc pr.2) i) τ)) := by
              refine continuous_finsetSum _ fun τ _ => ?_
              refine (D.A s ν τ).continuous_of_finiteDimensional.comp ?_
              refine Fin.cases ?_ (fun j => ?_) τ
              · simp only [Fin.cons_zero]; exact continuous_const
              · simp only [Fin.cons_succ]
                exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp (hsnoc s)
            have h1 : IsClosed {pr : Hist n s × EuclideanSpace ℝ (Fin n) | pr.2 ∈ D.Xc (s + 1)} :=
              hX.2.2.isClosed.preimage continuous_snd
            have h2 : IsClosed {pr : Hist n s × EuclideanSpace ℝ (Fin n) |
                ∀ i, D.g s ν (pr.1.snoc pr.2) i ≤ 0} := by
              have : {pr : Hist n s × EuclideanSpace ℝ (Fin n) | ∀ i, D.g s ν (pr.1.snoc pr.2) i ≤ 0} =
                  ⋂ i, (fun pr : Hist n s × EuclideanSpace ℝ (Fin n) => D.g s ν (pr.1.snoc pr.2) i) ⁻¹'
                    Set.Iic 0 := by
                ext pr; simp
              rw [this]
              exact isClosed_iInter fun i => (((hg i).2.2).comp (hsnoc s)).isClosed_preimage 0
            have h3 := isClosed_eq hcont (continuous_const (y := D.b s ν))
            exact h1.inter (h2.inter h3)
          have hstage : ∀ s (ν : V s), s < T → ∀ W : Hist n (s + 1) → EReal, LowerSemicontinuous W →
              (∀ z, W z ≠ ⊥) → LowerSemicontinuous (D.stageVal s ν W) ∧ ∀ x, D.stageVal s ν W x ≠ ⊥ := by
            intro s ν hs W hW hWb
            obtain ⟨hX, hν⟩ := hH2.2 s hs
            obtain ⟨⟨hfp, -, hfl⟩, -, -⟩ := hν ν
            set F := fun pr : Hist n s × EuclideanSpace ℝ (Fin n) =>
              D.f s ν (pr.1.snoc pr.2) + W (pr.1.snoc pr.2) with hFdef
            have hFl : LowerSemicontinuous F := (hfl.comp (hsnoc s)).add' (hW.comp (hsnoc s))
              fun pr => EReal.continuousAt_add (Or.inr (hWb _)) (Or.inl (hfp.1 _))
            have hFb : ∀ pr, F pr ≠ ⊥ := fun pr => EReal.add_ne_bot_iff.mpr ⟨hfp.1 _, hWb _⟩
            have hC := hfeasC s ν hs
            have hK : ∀ x, IsCompact (D.feas s ν x) := fun x =>
              hX.2.2.of_isClosed_subset (hC.preimage (Continuous.prodMk_right x)) (fun y hy => hy.1)
            have hmin : ∀ x, (D.feas s ν x).Nonempty → ∃ y ∈ D.feas s ν x, D.stageVal s ν W x = F (x, y) := by
              intro x hne
              obtain ⟨y, hy, hm⟩ := LowerSemicontinuousOn.exists_isMinOn hne (hK x)
                ((hFl.comp (Continuous.prodMk_right x)).lowerSemicontinuousOn _)
              exact ⟨y, hy, le_antisymm (iInf₂_le y hy) (le_iInf₂ fun z hz => isMinOn_iff.mp hm z hz)⟩
            have htop : ∀ x, ¬ (D.feas s ν x).Nonempty → D.stageVal s ν W x = ⊤ := by
              intro x hne
              rw [Set.not_nonempty_iff_eq_empty] at hne
              unfold TreeModel.stageVal; rw [hne]; simp
            refine ⟨?_, fun x => ?_⟩
            · rw [lowerSemicontinuous_iff_isClosed_preimage]
              intro c
              by_cases hc : c = ⊤
              · subst hc; simp
              refine IsSeqClosed.isClosed fun xs x hxs hlim => ?_
              have hne : ∀ j, (D.feas s ν (xs j)).Nonempty := by
                intro j; by_contra h
                have := hxs j
                simp only [Set.mem_preimage, Set.mem_Iic, htop _ h, top_le_iff] at this
                exact hc this
              choose y hy hval using fun j => hmin (xs j) (hne j)
              obtain ⟨y0, -, ψ, hψ, hly⟩ := hX.2.2.tendsto_subseq (fun j => (hy j).1)
              have hl2 : Tendsto (fun j => (xs (ψ j), y (ψ j))) atTop (𝓝 (x, y0)) :=
                (hlim.comp hψ.tendsto_atTop).prodMk_nhds hly
              have hmem : (x, y0) ∈ {pr : Hist n s × EuclideanSpace ℝ (Fin n) | pr.2 ∈ D.feas s ν pr.1} :=
                hC.mem_of_tendsto hl2 (Eventually.of_forall fun j => hy (ψ j))
              have hle : F (x, y0) ≤ c := (hFl.isClosed_preimage c).mem_of_tendsto hl2
                (Eventually.of_forall fun j => by
                  show F (xs (ψ j), y (ψ j)) ≤ c
                  rw [← hval]; exact hxs (ψ j))
              exact (show D.stageVal s ν W x ≤ F (x, y0) from iInf₂_le y0 hmem).trans hle
            · by_cases hne : (D.feas s ν x).Nonempty
              · obtain ⟨y, -, hv⟩ := hmin x hne
                rw [hv]; exact hFb _
              · rw [htop x hne]; exact top_ne_bot
          have hQaux : ∀ r s, s + r + 1 ≤ T → ∀ ν : V s,
              LowerSemicontinuous (D.Qaux r s ν) ∧ ∀ z, D.Qaux r s ν z ≠ ⊥ := by
            intro r
            induction r with
            | zero =>
              intro s hs ν
              exact ⟨lowerSemicontinuous_const, fun _ => EReal.zero_ne_bot⟩
            | succ r ih =>
              intro s hs ν
              have hs' : s + 1 < T := by omega
              have hch : ∀ m : D.Child s ν,
                  LowerSemicontinuous (D.stageVal (s + 1) m.val (D.Qaux r (s + 1) m.val)) ∧
                  ∀ x, D.stageVal (s + 1) m.val (D.Qaux r (s + 1) m.val) x ≠ ⊥ := fun m =>
                hstage (s + 1) m.val hs' _ (ih (s + 1) (by omega) m.val).1 (ih (s + 1) (by omega) m.val).2
              obtain ⟨-, hΦ, -, hPne, -, hP⟩ := hS s hs' ν
              have hw : ∀ a ∈ D.Prisk s ν,
                  LowerSemicontinuous (fun x => D.wsum s ν a
                    (fun m => D.stageVal (s + 1) m.val (D.Qaux r (s + 1) m.val) x)) ∧
                  ∀ x, D.wsum s ν a (fun m => D.stageVal (s + 1) m.val (D.Qaux r (s + 1) m.val) x) ≠ ⊥ := by
                intro a ha
                classical
                have hc : ∀ m, 0 ≤ a m * D.Φ s ν m := fun m => mul_nonneg ((hP a ha).1 m) (hΦ m).le
                unfold TreeModel.wsum
                exact hsum s ν _ (fun m => (hcmul _ _ (hc m) _ (hch m).1 (hch m).2).1)
                  (fun m => (hcmul _ _ (hc m) _ (hch m).1 (hch m).2).2) Finset.univ
              refine ⟨?_, fun z => ?_⟩
              · show LowerSemicontinuous (fun x => D.rho s ν
                  (fun m => D.stageVal (s + 1) m.val (D.Qaux r (s + 1) m.val) x))
                unfold TreeModel.rho
                exact lowerSemicontinuous_biSup fun a ha => (hw a ha).1
              · show D.rho s ν (fun m => D.stageVal (s + 1) m.val (D.Qaux r (s + 1) m.val) z) ≠ ⊥
                obtain ⟨a, ha⟩ := hPne
                refine ne_bot_of_le_ne_bot ((hw a ha).2 z) ?_
                exact le_iSup₂_of_le a ha le_rfl
          have hcoreR : ∀ d : ℕ, ∀ (Qc : Hist n d → ℝ → Prop) (N : Set (Hist n d)) (xs : Hist n d)
              (u b : ℕ → Hist n d) (q t : ℕ → ℝ) (M δ : ℝ), 0 < δ → N ∈ 𝓝 xs →
              (∀ z ∈ N, ∃ c, Qc z c) → (∀ z c c', Qc z c → c ≤ c' → Qc z c') →
              Tendsto u atTop (𝓝 xs) →
              (∀ i, q i ≤ t i + δ / 2) → (∀ i z c, Qc z c → t i + inner ℝ (b i) (z - u i) ≤ c) →
              (∀ i j, i < j → t i + inner ℝ (b i) (u j - u i) ≤ q j - δ) → (∀ i, M ≤ q i) → False := by
            intro d Qc N xs u b q t M δ hδ hN hfin hup hu ha hb hc hM
            obtain ⟨bs, hxs, hsub⟩ := exists_mem_interior_convexHull_affineBasis hN
            have hC : ∃ C, ∀ z ∈ Set.range bs, Qc z C := by
              choose c hcc using fun i => hfin (bs i) (hsub (subset_convexHull ℝ _ ⟨i, rfl⟩))
              obtain ⟨C, hCC⟩ := (Set.finite_range c).bddAbove
              refine ⟨C, ?_⟩
              rintro _ ⟨i, rfl⟩
              exact hup _ _ _ (hcc i) (hCC ⟨i, rfl⟩)
            obtain ⟨C, hC⟩ := hC
            have hhull : ∀ i, ∀ z ∈ convexHull ℝ (Set.range bs), t i + inner ℝ (b i) (z - u i) ≤ C := by
              intro i z hz
              have hconv : Convex ℝ {z : Hist n d | t i + inner ℝ (b i) (z - u i) ≤ C} := by
                intro z1 h1 z2 h2 a1 a2 ha1 ha2 hsum
                simp only [Set.mem_ofPred_eq, inner_sub_right, inner_add_right, inner_smul_right] at *
                have e1 := mul_le_mul_of_nonneg_left h1 ha1
                have e2 := mul_le_mul_of_nonneg_left h2 ha2
                have : a2 = 1 - a1 := by linarith
                subst this
                nlinarith
              exact convexHull_min (fun w hw => hb i w C (hC w hw)) hconv hz
            obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior xs hxs
            have hev : ∀ᶠ i in atTop, u i ∈ Metric.ball xs (ρ / 2) :=
              hu (Metric.ball_mem_nhds _ (by linarith))
            obtain ⟨i0, hi0⟩ := eventually_atTop.mp hev
            have ht : ∀ i, M - δ / 2 ≤ t i := fun i => by linarith [ha i, hM i]
            have hhull' : ∀ i, i0 ≤ i → ∀ w : Hist n d, ‖w‖ < ρ / 2 → t i + inner ℝ (b i) w ≤ C := by
              intro i hi w hw
              have hmem : u i + w ∈ convexHull ℝ (Set.range bs) := by
                refine interior_subset (hball ?_)
                have := hi0 i hi
                rw [Metric.mem_ball, dist_eq_norm] at this ⊢
                have e : u i + w - xs = (u i - xs) + w := by abel
                rw [e]
                linarith [norm_add_le (u i - xs) w]
              have := hhull i _ hmem
              rwa [add_sub_cancel_left] at this
            have hB : ∀ i, i0 ≤ i → ‖b i‖ ≤ (C - M + δ / 2) * (4 / ρ) := by
              intro i hi
              by_cases h0 : b i = 0
              · rw [h0, norm_zero]
                have h1 := hhull' i hi 0 (by simpa using hρ)
                rw [inner_zero_right] at h1
                have := ht i
                have : 0 ≤ C - M + δ / 2 := by linarith
                positivity
              · have hn : 0 < ‖b i‖ := norm_pos_iff.mpr h0
                have h1 := hhull' i hi ((ρ / 4 / ‖b i‖) • b i) (by
                  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']; linarith)
                rw [inner_smul_right, real_inner_self_eq_norm_sq] at h1
                have e : ρ / 4 / ‖b i‖ * ‖b i‖ ^ 2 = ρ / 4 * ‖b i‖ := by field_simp
                rw [e] at h1
                have h2 : ρ / 4 * ‖b i‖ ≤ C - M + δ / 2 := by linarith [ht i]
                calc ‖b i‖ = (ρ / 4 * ‖b i‖) * (4 / ρ) := by field_simp
                  _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
            set B := (C - M + δ / 2) * (4 / ρ)
            have hq : ∀ i, q (i + i0) ∈ Set.Icc M (C + δ / 2) := by
              intro i
              refine ⟨hM _, ?_⟩
              have h1 := hhull' (i + i0) (by omega) 0 (by simpa using hρ)
              rw [inner_zero_right] at h1
              linarith [ha (i + i0)]
            obtain ⟨q0, -, χ, hχ, hlim⟩ := (isCompact_Icc).tendsto_subseq hq
            have hu' : Tendsto (fun l => u (χ l + i0)) atTop (𝓝 xs) :=
              hu.comp ((tendsto_add_atTop_iff_nat i0).mpr tendsto_id |>.comp hχ.tendsto_atTop)
            have hs : Tendsto (fun l : ℕ => l + 1) atTop atTop := tendsto_add_atTop_nat 1
            have hL : Tendsto (fun l => (q (χ (l + 1) + i0) - q (χ l + i0)) +
                B * ‖u (χ (l + 1) + i0) - u (χ l + i0)‖) atTop (𝓝 ((q0 - q0) + B * ‖xs - xs‖)) :=
              ((hlim.comp hs).sub hlim).add (((hu'.comp hs).sub hu').norm.const_mul B)
            have hge : ∀ l, δ / 2 ≤ (q (χ (l + 1) + i0) - q (χ l + i0)) +
                B * ‖u (χ (l + 1) + i0) - u (χ l + i0)‖ := by
              intro l
              have hlt : χ l < χ (l + 1) := hχ (Nat.lt_succ_self l)
              have h1 := hc (χ l + i0) (χ (l + 1) + i0) (by omega)
              have h2 := ha (χ l + i0)
              have h3 := abs_real_inner_le_norm (b (χ l + i0)) (u (χ (l + 1) + i0) - u (χ l + i0))
              have h4 := mul_le_mul_of_nonneg_right (hB (χ l + i0) (by omega))
                (norm_nonneg (u (χ (l + 1) + i0) - u (χ l + i0)))
              have h5 := (abs_le.mp h3).1
              linarith
            have := ge_of_tendsto' hL hge
            simp at this
            linarith
          have hcore : ∀ d : ℕ, ∀ (K : Set (Hist n d)) (Q : Hist n d → EReal) (Qm : ℕ → Hist n d → EReal)
              (x β : ℕ → Hist n d) (θ : ℕ → EReal) (S : ℕ → Prop) (e : ℝ), 0 < e → IsCompact K →
              LowerSemicontinuous Q → (∀ z, Q z ≠ ⊥) → (∀ z ∈ Metric.cthickening e K, Q z < ⊤) →
              (∀ k z, Qm k z ≤ Qm (k + 1) z) → (∀ k z, Qm k z ≤ Q z) → (∀ k, x k ∈ K) →
              (∀ k, S k → ∀ z, θ k + ((inner ℝ (β k) (z - x k) : ℝ) : EReal) ≤ Qm (k + 1) z) →
              (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, S k → Q (x k) ≤ θ k + (δ : EReal)) →
              ∀ δ : ℝ, 0 < δ → ¬ ∃ᶠ k in atTop, Qm k (x k) - Q (x k) ≤ ((-δ : ℝ) : EReal) ∧ S k := by
            intro d K Q Qm x β θ S e he hK hQl hQb hQt hm hv hxK hcut hgap δ hδ hfr
            have hm' : ∀ z, Monotone (fun k => Qm k z) := fun z => monotone_nat_of_le_succ fun k => hm k z
            obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop
              (hfr.and_eventually (hgap (δ / 2) (by linarith)))
            obtain ⟨xs, hxs, ψ, hψ, hlim⟩ := hK.tendsto_subseq (fun i => hxK (φ i))
            have hQfin : ∀ k, ∃ c : ℝ, Q (x k) = c := fun k => by
              have h1 := hQt _ (Metric.self_subset_cthickening _ (hxK k))
              exact ⟨(Q (x k)).toReal, (EReal.coe_toReal h1.ne (hQb _)).symm⟩
            choose qq hqq using hQfin
            have hθ : ∀ i, ∃ c : ℝ, θ (φ i) = c := by
              intro i
              obtain ⟨⟨-, hS⟩, hg⟩ := hP i
              have h1 := hg hS
              have h2 := (hcut _ hS (x (φ i))).trans (hv _ _)
              rw [sub_self, inner_zero_right, EReal.coe_zero, add_zero, hqq] at h2
              rw [hqq] at h1
              refine ⟨(θ (φ i)).toReal, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h2) ?_).symm⟩
              intro h
              rw [h, EReal.bot_add] at h1
              exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
            choose tt htt using hθ
            obtain ⟨z0, hz0, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨x 0, hxK 0⟩ hK
              (hQl.lowerSemicontinuousOn K)
            have hz0t := hQt z0 (Metric.self_subset_cthickening _ hz0)
            have hz0c : Q z0 = ((Q z0).toReal : EReal) := (EReal.coe_toReal hz0t.ne (hQb z0)).symm
            refine hcoreR d (fun z c => Q z ≤ (c : EReal)) (Metric.cthickening e K) xs
              (fun i => x (φ (ψ i))) (fun i => β (φ (ψ i))) (fun i => qq (φ (ψ i))) (fun i => tt (ψ i))
              (Q z0).toReal δ hδ ?_ ?_ ?_ hlim ?_ ?_ ?_ ?_
            · refine mem_of_superset (Metric.closedBall_mem_nhds xs he) ?_
              exact Metric.closedBall_subset_cthickening hxs e
            · intro z hz
              exact ⟨(Q z).toReal, EReal.le_coe_toReal (hQt z hz).ne⟩
            · intro z c c' h hcc
              exact h.trans (EReal.coe_le_coe_iff.mpr hcc)
            · intro i
              obtain ⟨⟨-, hS⟩, hg⟩ := hP (ψ i)
              have h1 := hg hS
              rw [hqq, htt, ← EReal.coe_add] at h1
              exact EReal.coe_le_coe_iff.mp h1
            · intro i z c hz
              obtain ⟨⟨-, hS⟩, hg⟩ := hP (ψ i)
              have h1 := ((hcut _ hS z).trans (hv _ z)).trans hz
              rw [htt, ← EReal.coe_add] at h1
              exact EReal.coe_le_coe_iff.mp h1
            · intro i j hij
              obtain ⟨⟨-, hS⟩, hg⟩ := hP (ψ i)
              obtain ⟨⟨hG, -⟩, -⟩ := hP (ψ j)
              have hlt : φ (ψ i) + 1 ≤ φ (ψ j) := hφ (hψ hij)
              have h1 := (hcut _ hS (x (φ (ψ j)))).trans (hm' (x (φ (ψ j))) hlt)
              rw [htt, ← EReal.coe_add] at h1
              rw [hqq] at hG
              simp only at h1
              revert h1 hG
              generalize Qm (φ (ψ j)) (x (φ (ψ j))) = A
              intro hG h1
              induction A using EReal.rec with
              | bot => exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot _)
              | top => rw [EReal.top_sub_coe] at hG; exact absurd (top_le_iff.mp hG) (EReal.coe_ne_top _)
              | coe a =>
                rw [← EReal.coe_sub] at hG
                have e1 := EReal.coe_le_coe_iff.mp hG
                have e2 := EReal.coe_le_coe_iff.mp h1
                linarith
            · intro i
              have h1 := isMinOn_iff.mp hmin _ (hxK (φ (ψ i)))
              rw [hz0c, hqq] at h1
              exact EReal.coe_le_coe_iff.mp h1
          have hdet0 : ∀ (r r' : TreeRunData n V) (ys ys' : ℕ → D.Path), D.IsRun3 R ys r → D.IsRun3 R ys' r' →
              ∀ k, (∀ j, j < k → ys (j + 1) = ys' (j + 1)) →
              (∀ s, s < T → ∀ ν : V s, r.Qm k s ν = r'.Qm k s ν) ∧
              (∀ s, s < T → ∀ ν : V s, r.hist D (k + 1) s ν = r'.hist D (k + 1) s ν) := by
            intro r r' ys ys' hr hr' k
            obtain ⟨h1, h2, h3, h4⟩ := hr
            obtain ⟨h1', h2', h3', h4'⟩ := hr'
            have hx : ∀ k, (∀ s, s < T → ∀ ν : V s, r.Qm k s ν = r'.Qm k s ν) →
                (∀ s, s < T → ∀ ν : V s, r.hist D (k + 1) s ν = r'.hist D (k + 1) s ν) := by
              intro k hQ s
              induction s with
              | zero =>
                intro hs ν
                have e1 := (h3 k 0 hs ν).1
                have e2 := (h3' k 0 hs ν).1
                simp only [TreeRunData.phist] at e1 e2
                simp only [TreeRunData.hist]
                rw [e1, e2, hQ 0 hs ν]
              | succ s ih =>
                intro hs ν
                have e1 := (h3 k (s + 1) hs ν).1
                have e2 := (h3' k (s + 1) hs ν).1
                simp only [TreeRunData.phist] at e1 e2
                simp only [TreeRunData.hist]
                rw [e1, e2, hQ (s + 1) hs ν, ih (by omega)]
            induction k with
            | zero =>
              intro _
              have hQ : ∀ s, s < T → ∀ ν : V s, r.Qm 0 s ν = r'.Qm 0 s ν := by
                intro s hs ν
                by_cases hl : s + 1 = T
                · rw [(h2 0 s hl ν).1, (h2' 0 s hl ν).1]
                · rw [h1 s (by omega) ν, h1' s (by omega) ν]
              exact ⟨hQ, hx 0 hQ⟩
            | succ k ih =>
              intro hys
              obtain ⟨hQ, hh⟩ := ih (fun j hj => hys j (by omega))
              have hyk := hys k (by omega)
              have hQ' : ∀ s, s < T → ∀ ν : V s, r.Qm (k + 1) s ν = r'.Qm (k + 1) s ν := by
                intro s hs ν
                by_cases hl : s + 1 = T
                · rw [(h2 (k + 1) s hl ν).1, (h2' (k + 1) s hl ν).1]
                have hs' : s + 1 < T := by omega
                obtain ⟨hc, hq⟩ := h4 k s hs' ν
                obtain ⟨hc', hq'⟩ := h4' k s hs' ν
                have hQc : ∀ m : V (s + 1), r.Qm k (s + 1) m = r'.Qm k (s + 1) m := hQ (s + 1) hs'
                simp only [← hh s hs ν, ← hQc, ← hQ s hs ν] at hc' hq'
                simp only at hc
                have hθβ : r.θ (k + 1) s ν = r'.θ (k + 1) s ν ∧ r.β (k + 1) s ν = r'.β (k + 1) s ν := by
                  by_cases hν : ν = ys (k + 1) ⟨s, by omega⟩
                  · have hν' : ν = ys' (k + 1) ⟨s, by omega⟩ := by rw [← hyk]; exact hν
                    rw [if_pos hν] at hc
                    rw [if_pos hν'] at hc'
                    obtain ⟨-, -, -, a1, a2⟩ := hc
                    obtain ⟨-, -, -, b1, b2⟩ := hc'
                    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
                  · have hν' : ¬ ν = ys' (k + 1) ⟨s, by omega⟩ := by rw [← hyk]; exact hν
                    rw [if_neg hν] at hc
                    rw [if_neg hν'] at hc'
                    obtain ⟨a1, a2, -⟩ := hc
                    obtain ⟨b1, b2, -⟩ := hc'
                    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
                rw [hq, hq', hθβ.1, hθβ.2]
              exact ⟨hQ', hx (k + 1) hQ'⟩
          obtain ⟨hmeas, hindep, hfirst, hpar, hlaw⟩ := hSample
          have hprob : ∀ s (hs : s < T) (ν : V s), ∃ c : ENNReal, c ≠ 0 ∧ ∀ k,
              P {ω | ξ (k + 1) ω ⟨s, hs⟩ = ν} = c := by
            intro s
            induction s with
            | zero =>
              intro hs ν
              refine ⟨1, one_ne_zero, fun k => ?_⟩
              have : {ω | ξ (k + 1) ω ⟨0, hs⟩ = ν} = Set.univ := by
                ext ω; simp [hfirst k ω, D.first_unique ν]
              rw [this, measure_univ]
            | succ s ih =>
              intro hs ν
              obtain ⟨c, hc, hck⟩ := ih (by omega) (D.parent s ν)
              refine ⟨ENNReal.ofReal (D.Φ s (D.parent s ν) ⟨ν, rfl⟩) * c, ?_, fun k => ?_⟩
              · refine mul_ne_zero ?_ hc
                have := (hS s hs (D.parent s ν)).2.1 ⟨ν, rfl⟩
                simpa using this
              · rw [hlaw k s hs ν, hck k]
          have hBC : ∀ s (hs : s < T) (ν : V s) (E : ℕ → Set Ω),
              (∀ k ω ω', (∀ j, j < k → ξ (j + 1) ω = ξ (j + 1) ω') → ω ∈ E k → ω' ∈ E k) →
              ∀ᵐ ω ∂P, (∃ᶠ k in atTop, ω ∈ E k) → ∃ᶠ k in atTop, ω ∈ E k ∧ ξ (k + 1) ω ⟨s, hs⟩ = ν := by
            intro s hs ν E hE
            obtain ⟨c, hc0, hc⟩ := hprob s hs ν
            let mX : ℕ → MeasurableSpace Ω := fun j => MeasurableSpace.comap (ξ (j + 1)) inferInstance
            have hmX : ∀ j, mX j ≤ ‹MeasurableSpace Ω› := fun j => (hmeas j).comap_le
            let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
              { seq := fun k => ⨆ j ∈ Set.Iio k, mX j
                mono' := fun a b hab => biSup_mono fun j hj => lt_of_lt_of_le hj hab
                le' := fun k => iSup₂_le fun j _ => hmX j }
            have hXm : ∀ k j, j < k → ∀ A : Set D.Path, MeasurableSet[ℱ k] (ξ (j + 1) ⁻¹' A) := by
              intro k j hj A
              have h1 : mX j ≤ ℱ k := le_iSup₂_of_le (f := fun j (_ : j ∈ Set.Iio k) => mX j) j hj le_rfl
              exact h1 _ ⟨A, (Set.toFinite A).measurableSet, rfl⟩
            have hEm : ∀ k, MeasurableSet[ℱ k] (E k) := by
              intro k
              have : E k = ⋃ v ∈ {v : Fin k → D.Path | ∃ ω ∈ E k, ∀ j, ξ (j.val + 1) ω = v j},
                  ⋂ j : Fin k, ξ (j.val + 1) ⁻¹' {v j} := by
                ext ω
                simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
                constructor
                · intro h
                  exact ⟨fun j => ξ (j.val + 1) ω, ⟨ω, h, fun j => rfl⟩, fun j => rfl⟩
                · rintro ⟨v, ⟨ω', h', hv⟩, hω⟩
                  exact hE k ω' ω (fun j hj => (hv ⟨j, hj⟩).trans (hω ⟨j, hj⟩).symm) h'
              rw [this]
              refine MeasurableSet.biUnion (Set.toFinite _).countable fun v _ => ?_
              exact MeasurableSet.iInter fun j => hXm k j.val j.2 _
            let X : ℕ → Set Ω := fun k => ξ (k + 1) ⁻¹' {y | y ⟨s, hs⟩ = ν}
            have hXk : ∀ k, MeasurableSet[ℱ (k + 1)] (X k) := fun k => hXm (k + 1) k (Nat.lt_succ_self k) _
            let A : ℕ → Set Ω := fun k => Nat.casesOn k ∅ (fun k => E k ∩ X k)
            have hA : ∀ k, MeasurableSet[ℱ k] (A k) := by
              intro k
              cases k with
              | zero => exact @MeasurableSet.empty Ω (ℱ 0)
              | succ k => exact @MeasurableSet.inter Ω (ℱ (k + 1)) _ _ (ℱ.mono (Nat.le_succ k) _ (hEm k)) (hXk k)
            have hcond : ∀ k, P[(A (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[P]
                (E k).indicator (fun _ => c.toReal) := by
              intro k
              have hXint : Integrable ((X k).indicator (1 : Ω → ℝ)) P :=
                (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hXk k))
              have e1 : (A (k + 1)).indicator (1 : Ω → ℝ) = (E k).indicator ((X k).indicator (1 : Ω → ℝ)) := by
                show (E k ∩ X k).indicator (1 : Ω → ℝ) = _
                rw [Set.indicator_indicator]
              rw [e1]
              refine (condExp_indicator hXint (hEm k)).trans ?_
              have hind : Indep (mX k) (ℱ k) P := by
                have h := indep_iSup_of_disjoint (S := {k}) (T := Set.Iio k) hmX
                  ((iIndepFun_iff_iIndep _ _ _).mp hindep) (by simp)
                rw [iSup_singleton] at h
                exact h
              have hXs : MeasurableSet[mX k] (X k) := ⟨_, (Set.toFinite _).measurableSet, rfl⟩
              have e2 : P[(X k).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[P] fun _ => ∫ ω, (X k).indicator (1 : Ω → ℝ) ω ∂P :=
                condExp_indep_eq (hmX k) (ℱ.le k) (stronglyMeasurable_one.indicator hXs) hind
              have e3 : ∫ ω, (X k).indicator (1 : Ω → ℝ) ω ∂P = c.toReal := by
                rw [integral_indicator_one (hmX k _ hXs), Measure.real, ← hc k]; rfl
              rw [e3] at e2
              filter_upwards [e2] with ω hω
              simp only [Set.indicator, hω]
            have hcpos : 0 < c.toReal := by
              refine ENNReal.toReal_pos hc0 ?_
              rw [← hc 0]; exact measure_ne_top _ _
            filter_upwards [ae_mem_limsup_atTop_iff P hA, ae_all_iff.mpr hcond] with ω h1 h2 hfr
            have h3 : Tendsto (fun N => ∑ k ∈ Finset.range N, (P[(A (k + 1)).indicator (1 : Ω → ℝ) | ℱ k]) ω)
                atTop atTop := by
              have e : (fun N => ∑ k ∈ Finset.range N, (P[(A (k + 1)).indicator (1 : Ω → ℝ) | ℱ k]) ω) =
                  fun N => ∑ k ∈ Finset.range N, (E k).indicator (fun _ => c.toReal) ω :=
                funext fun N => Finset.sum_congr rfl fun k _ => h2 k
              rw [e]
              have hnn : ∀ k, 0 ≤ (E k).indicator (fun _ => c.toReal) ω := fun k =>
                Set.indicator_nonneg (fun _ _ => hcpos.le) ω
              rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg hnn]
              intro hsum
              have hz := hsum.tendsto_atTop_zero
              have hev := hz.eventually (gt_mem_nhds hcpos)
              obtain ⟨k, hk1, hk2⟩ := (hfr.and_eventually hev).exists
              rw [Set.indicator_of_mem hk1] at hk2
              exact lt_irrefl _ hk2
            have h4 := h1.mpr h3
            rw [mem_limsup_iff_frequently_mem] at h4
            rw [frequently_atTop] at h4 ⊢
            intro a
            obtain ⟨b, hb, hb'⟩ := h4 (a + 1)
            obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
            exact ⟨k, by omega, hb'.1, hb'.2⟩
          have hKc : ∀ s, s ≤ T → IsCompact (D.prodSet s) := by
            intro s hs
            have h1 : IsCompact (Set.pi Set.univ (fun i : Fin s => D.Xc (i.val + 1))) :=
              isCompact_univ_pi fun i => (hH2.2 i.val (by omega)).1.2.2
            have h2 : D.prodSet s = (WithLp.toLp 2) '' (Set.pi Set.univ (fun i : Fin s => D.Xc (i.val + 1))) := by
              ext x
              constructor
              · intro hx
                exact ⟨fun i => x i, fun i _ => hx i, rfl⟩
              · rintro ⟨w, hw, rfl⟩ i
                exact hw i trivial
            rw [h2]
            exact h1.image (PiLp.continuous_toLp 2 _)
          have hsnocK0 : ∀ s (x : Hist n s) (y : EuclideanSpace ℝ (Fin n)), x ∈ D.prodSet s →
              y ∈ D.Xc (s + 1) → x.snoc y ∈ D.prodSet (s + 1) := by
            intro s x y hx hy i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa [Hist.snoc] using hy
            · simpa [Hist.snoc] using hx j
          have hsnocK : ∀ s, s < T → ∀ (x : Hist n s) (y : EuclideanSpace ℝ (Fin n)),
              x ∈ Metric.cthickening ε (D.prodSet s) →
              y ∈ D.Xc (s + 1) → x.snoc y ∈ Metric.cthickening ε (D.prodSet (s + 1)) := by
            intro s hs x y hx hy
            rw [(hKc s hs.le).cthickening_eq_biUnion_closedBall hH2.1.le] at hx
            simp only [Set.mem_iUnion, Metric.mem_closedBall] at hx
            obtain ⟨x', hx', hd⟩ := hx
            refine Metric.closedBall_subset_cthickening (hsnocK0 s x' y hx' hy) ε ?_
            rw [Metric.mem_closedBall]
            refine le_trans (le_of_eq ?_) hd
            rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2, Fin.sum_univ_castSucc]
            simp [Hist.snoc]
          have hsumcoe : ∀ {ι : Type _} (S : Finset ι) (A : ι → EReal) (b : ι → ℝ),
              ∑ i ∈ S, A i + ((∑ i ∈ S, b i : ℝ) : EReal) = ∑ i ∈ S, (A i + (b i : EReal)) := by
            classical
            intro ι S A b
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ← ih]
              ac_rfl
          have hrho : ∀ s, s + 1 < T → ∀ (ν : V s) (Z Z' : D.Child s ν → EReal) (c : ℝ),
              (∀ m, Z m ≤ Z' m + (c : EReal)) → D.rho s ν Z ≤ D.rho s ν Z' + (c : EReal) := by
            classical
            intro s hs ν Z Z' c hZ
            obtain ⟨-, hΦ, -, -, -, hP⟩ := hS s hs ν
            unfold TreeModel.rho
            refine iSup₂_le fun a ha => ?_
            refine le_trans ?_ (add_le_add (le_iSup₂_of_le a ha le_rfl) le_rfl)
            obtain ⟨ha0, hsum1⟩ := hP a ha
            have hcn : ∀ m, 0 ≤ a m * D.Φ s ν m := fun m => mul_nonneg (ha0 m) (hΦ m).le
            unfold TreeModel.wsum
            have hc1 : c = ∑ m, (a m * D.Φ s ν m) * c := by
              rw [← Finset.sum_mul, hsum1, one_mul]
            conv_rhs => rw [hc1]
            rw [hsumcoe]
            refine Finset.sum_le_sum fun m _ => ?_
            rw [EReal.coe_mul (a m * D.Φ s ν m) c,
              ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (hcn m))
              (EReal.coe_ne_top _)]
            exact mul_le_mul_of_nonneg_left (hZ m) (EReal.coe_nonneg.mpr (hcn m))
          have hrhoc : ∀ s, s + 1 < T → ∀ (ν : V s) (Z : D.Child s ν → EReal) (c : ℝ),
              (∀ m, Z m ≤ (c : EReal)) → D.rho s ν Z ≤ (c : EReal) := by
            intro s hs ν Z c hZ
            have h := hrho s hs ν Z (fun _ => 0) c (fun m => by rw [zero_add]; exact hZ m)
            refine h.trans ?_
            have : D.rho s ν (fun _ => 0) ≤ 0 := by
              unfold TreeModel.rho TreeModel.wsum
              refine iSup₂_le fun a ha => ?_
              simp
            calc _ ≤ (0 : EReal) + c := add_le_add this le_rfl
              _ = c := zero_add _
          have hQtop : ∀ r s, s + r + 1 ≤ T → ∀ ν : V s, ∀ z ∈ Metric.cthickening ε (D.prodSet (s + 1)),
              D.Qaux r s ν z < ⊤ := by
            intro r
            induction r with
            | zero => intro s hs ν z hz; exact EReal.zero_lt_top
            | succ r ih =>
              intro s hs ν z hz
              have hs' : s + 1 < T := by omega
              have hch : ∀ m : D.Child s ν, ∃ c : ℝ,
                  D.stageVal (s + 1) m.val (D.Qaux r (s + 1) m.val) z ≤ (c : EReal) := by
                intro m
                obtain ⟨-, -, hf, hne, -⟩ := (hH2.2 (s + 1) hs').2 m.val
                obtain ⟨y, hy⟩ := hne z hz
                have h1 := hf z hz y hy.1
                have h2 := ih (s + 1) (by omega) m.val _ (hsnocK (s + 1) hs' z y hz hy.1)
                have h3 : D.stageVal (s + 1) m.val (D.Qaux r (s + 1) m.val) z < ⊤ :=
                  lt_of_le_of_lt (iInf₂_le y hy) (EReal.add_lt_top h1.ne h2.ne)
                exact ⟨_, EReal.le_coe_toReal h3.ne⟩
              choose c hc using hch
              obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
              refine lt_of_le_of_lt (hrhoc s hs' ν _ C fun m => (hc m).trans ?_) (EReal.coe_lt_top C)
              exact EReal.coe_le_coe_iff.mpr (hC ⟨m, rfl⟩)
          have hQrec : ∀ s, s + 1 < T → ∀ (ν : V s), D.Q s ν =
              fun z => D.rho s ν (fun m => D.stageVal (s + 1) m.val (D.Q (s + 1) m.val) z) := by
            intro s hs ν
            unfold TreeModel.Q
            have : T - (s + 1) = (T - (s + 1 + 1)) + 1 := by omega
            rw [this]; rfl
          have hhistK : ∀ ω k s, s < T → ∀ ν : V s, (r ω).hist D (k + 1) s ν ∈ D.prodSet (s + 1) := by
            intro ω k s
            obtain ⟨-, -, h3, -⟩ := hr ω
            induction s with
            | zero =>
              intro hs ν
              exact hsnocK0 0 _ _ (fun i => i.elim0) (h3 k 0 hs ν).2.1.1
            | succ s ih =>
              intro hs ν
              exact hsnocK0 (s + 1) _ _ (ih (by omega) _) (h3 k (s + 1) hs ν).2.1.1
          have hER : ∀ (A B : EReal) (δ : ℝ), A ≤ B → ((-δ : ℝ) : EReal) < A - B → B ≤ A + (δ : EReal) := by
            intro A B δ hAB h
            induction A using EReal.rec with
            | bot => simp at h
            | top => simp at hAB; subst hAB; simp at h
            | coe a =>
              induction B using EReal.rec with
              | bot => simp
              | top => simp at h
              | coe b =>
                rw [← EReal.coe_sub] at h
                rw [← EReal.coe_add]
                have := EReal.coe_lt_coe_iff.mp h
                exact EReal.coe_le_coe_iff.mpr (by linarith)
          have hpre : ∀ᵐ ω ∂P, ∀ s, s < T → ∀ ν : V s,
              Tendsto (fun k => (r ω).Qm k s ν ((r ω).hist D (k + 1) s ν) -
                D.Q s ν ((r ω).hist D (k + 1) s ν)) atTop (𝓝 0) := by
            have hall : ∀ᵐ ω ∂P, ∀ s (hs : s < T) (ν : V s) (j : ℕ),
                (∃ᶠ k in atTop, (r ω).Qm k s ν ((r ω).hist D (k + 1) s ν) -
                  D.Q s ν ((r ω).hist D (k + 1) s ν) ≤ ((-(1 / ((j : ℝ) + 1)) : ℝ) : EReal)) →
                ∃ᶠ k in atTop, (r ω).Qm k s ν ((r ω).hist D (k + 1) s ν) -
                  D.Q s ν ((r ω).hist D (k + 1) s ν) ≤ ((-(1 / ((j : ℝ) + 1)) : ℝ) : EReal) ∧
                  ξ (k + 1) ω ⟨s, hs⟩ = ν := by
              rw [ae_all_iff]; intro s
              rw [ae_all_iff]; intro hs
              rw [ae_all_iff]; intro ν
              rw [ae_all_iff]; intro j
              refine hBC s hs ν (fun k => {ω | (r ω).Qm k s ν ((r ω).hist D (k + 1) s ν) -
                  D.Q s ν ((r ω).hist D (k + 1) s ν) ≤ ((-(1 / ((j : ℝ) + 1)) : ℝ) : EReal)}) ?_
              intro k ω ω' hω hmem
              obtain ⟨e1, e2⟩ := hdet0 (r ω) (r ω') _ _ (hr ω) (hr ω') k hω
              have hmem' : (r ω).Qm k s ν ((r ω).hist D (k + 1) s ν) -
                  D.Q s ν ((r ω).hist D (k + 1) s ν) ≤ ((-(1 / ((j : ℝ) + 1)) : ℝ) : EReal) := hmem
              rw [e1 s hs ν, e2 s hs ν] at hmem'
              exact hmem'
            filter_upwards [hall] with ω hω
            obtain ⟨h1, h2, h3, h4⟩ := hr ω
            have hback : ∀ d s, s + d + 1 = T → ∀ ν : V s,
                Tendsto (fun k => (r ω).Qm k s ν ((r ω).hist D (k + 1) s ν) -
                D.Q s ν ((r ω).hist D (k + 1) s ν)) atTop (𝓝 0) := by
              intro d
              induction d with
              | zero =>
                intro s hs ν
                have hQ : D.Q s ν = fun _ => 0 := by
                  unfold TreeModel.Q
                  have : T - (s + 1) = 0 := by omega
                  rw [this]; rfl
                have : (fun k => (r ω).Qm k s ν ((r ω).hist D (k + 1) s ν) -
                    D.Q s ν ((r ω).hist D (k + 1) s ν)) = fun _ => 0 := by
                  funext k
                  rw [(h2 k s (by omega) ν).1, hQ, sub_zero]
                rw [this]
                exact tendsto_const_nhds
              | succ d ih =>
                intro s hs ν
                have hs' : s + 1 < T := by omega
                have hs0 : s < T := by omega
                have hQl : LowerSemicontinuous (D.Q s ν) ∧ ∀ z, D.Q s ν z ≠ ⊥ := by
                  unfold TreeModel.Q
                  exact hQaux _ s (by omega) ν
                have hQt : ∀ z ∈ Metric.cthickening ε (D.prodSet (s + 1)), D.Q s ν z < ⊤ := by
                  unfold TreeModel.Q
                  exact hQtop _ s (by omega) ν
                have key := hcore (s + 1) (D.prodSet (s + 1)) (D.Q s ν) (fun k => (r ω).Qm k s ν)
                  (fun k => (r ω).hist D (k + 1) s ν) (fun k => (r ω).β (k + 1) s ν)
                  (fun k => (r ω).θ (k + 1) s ν) (fun k => ν = ξ (k + 1) ω ⟨s, hs0⟩) ε hH2.1
                  (hKc (s + 1) (by omega)) hQl.1 hQl.2 hQt (fun k z => hmono ω k s ν z hs0)
                  (fun k z => hvalid ω k s ν z hs0) (fun k => hhistK ω k s hs0 ν) ?_ ?_
                · have hno : ∀ j : ℕ, ∀ᶠ k in atTop, ((-(1 / ((j : ℝ) + 1)) : ℝ) : EReal) <
                      (r ω).Qm k s ν ((r ω).hist D (k + 1) s ν) - D.Q s ν ((r ω).hist D (k + 1) s ν) := by
                    intro j
                    have hk := key (1 / ((j : ℝ) + 1)) (by positivity)
                    by_contra hcon
                    rw [not_eventually] at hcon
                    refine hk ((hω s hs0 ν j (hcon.mono fun k hk => not_lt.mp hk)).mono ?_)
                    exact fun k hk => ⟨hk.1, hk.2.symm⟩
                  rw [tendsto_order]
                  refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun k =>
                    lt_of_le_of_lt (EReal.sub_nonpos.mpr (hvalid ω k s ν _ hs0)) hb⟩
                  obtain ⟨a', haa', ha'0⟩ := EReal.lt_iff_exists_real_btwn.mp ha
                  have ha'' : 0 < -a' := by
                    have : a' < 0 := by exact_mod_cast ha'0
                    linarith
                  obtain ⟨j, hj⟩ := exists_nat_one_div_lt ha''
                  filter_upwards [hno j] with k hk
                  refine (haa'.trans ?_).trans hk
                  exact EReal.coe_lt_coe_iff.mpr (by linarith)
                · intro k hSk z
                  have hq := (h4 k s hs' ν).2
                  show _ ≤ (r ω).Qm (k + 1) s ν z
                  rw [hq]
                  exact le_max_right _ _
                · intro δ hδ
                  have hev : ∀ m : D.Child s ν, ∀ᶠ k in atTop,
                      D.Q (s + 1) m.val ((r ω).hist D (k + 1) (s + 1) m.val) ≤
                      (r ω).Qm k (s + 1) m.val ((r ω).hist D (k + 1) (s + 1) m.val) + (δ : EReal) := by
                    intro m
                    have hI : Set.Ioi ((-δ : ℝ) : EReal) ∈ 𝓝 (0 : EReal) :=
                      Ioi_mem_nhds (by exact_mod_cast (by linarith : -δ < 0))
                    filter_upwards [ih (s + 1) (by omega) m.val hI] with k hk
                    exact hER _ _ δ (hvalid ω k (s + 1) m.val _ hs') hk
                  filter_upwards [eventually_all.mpr hev] with k hk hSk
                  obtain ⟨hc, -⟩ := h4 k s hs' ν
                  rw [if_pos hSk] at hc
                  obtain ⟨-, hwr, -, hθ, -⟩ := hc
                  rw [hθ, hwr, hQrec s hs' ν]
                  refine hrho s hs' ν _ _ δ ?_
                  rintro ⟨m, rfl⟩
                  obtain ⟨-, hyf, hymin⟩ := h3 k (s + 1) hs' m
                  have hkm := hk ⟨m, rfl⟩
                  simp only [TreeRunData.phist] at hyf hymin
                  simp only [TreeRunData.hist] at hkm
                  refine (iInf₂_le _ hyf).trans ?_
                  refine (add_le_add le_rfl hkm).trans ?_
                  rw [← add_assoc]
                  exact add_le_add (le_iInf₂ fun z hz => hymin z hz) le_rfl
            intro s hs ν
            exact hback (T - (s + 1)) s (by omega) ν
          have habs : ∀ (v F M Qv : ℕ → EReal) (c : EReal), (∀ k, F k ≠ ⊥) → (∀ k, F k ≠ ⊤) →
              (∀ k, v k = F k + M k) → (∀ k, v k ≤ c) → (∀ k, c ≤ F k + Qv k) → (∀ k, M k ≤ Qv k) →
              Tendsto (fun k => M k - Qv k) atTop (𝓝 0) → Tendsto v atTop (𝓝 c) := by
            intro v F M Qv c hFb hFt hv hvc hcF hMQ hg
            have hfin : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∃ m q : ℝ, M k = m ∧ Qv k = q ∧ -δ < m - q := by
              intro δ hδ
              have hI : Set.Ioi ((-δ : ℝ) : EReal) ∈ 𝓝 (0 : EReal) :=
                Ioi_mem_nhds (by exact_mod_cast (by linarith : -δ < 0))
              filter_upwards [hg hI] with k hk
              simp only [Set.mem_preimage, Set.mem_Ioi] at hk
              have hMk := hMQ k
              revert hk hMk
              generalize M k = A
              generalize Qv k = B
              intro hk hMk
              induction A using EReal.rec with
              | bot => simp at hk
              | top => simp at hMk; subst hMk; simp at hk
              | coe m =>
                induction B using EReal.rec with
                | bot => simp at hMk
                | top => simp at hk
                | coe q =>
                  refine ⟨m, q, rfl, rfl, ?_⟩
                  rw [← EReal.coe_sub] at hk
                  exact_mod_cast hk
            rw [tendsto_order]
            refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun k => (hvc k).trans_lt hb⟩
            obtain ⟨k0, m0, q0, hm0, hq0, -⟩ := (hfin 1 one_pos).exists
            have hct : c ≠ ⊤ := by
              intro h
              have := hcF k0
              rw [h, hq0] at this
              lift F k0 to ℝ using ⟨hFt k0, hFb k0⟩ with f0
              exact absurd this (by simp [← EReal.coe_add])
            have hcb : c ≠ ⊥ := ha.ne_bot
            lift c to ℝ using ⟨hct, hcb⟩ with c0
            obtain ⟨a', haa', ha'c⟩ := EReal.lt_iff_exists_real_btwn.mp ha
            have hδ : 0 < c0 - a' := by
              have : (a' : EReal) < c0 := ha'c
              have := EReal.coe_lt_coe_iff.mp this
              linarith
            filter_upwards [hfin _ hδ] with k ⟨m, q, hm, hq, hmq⟩
            have hck := hcF k
            rw [hv k, hm]
            rw [hq] at hck
            lift F k to ℝ using ⟨hFt k, hFb k⟩ with f
            rw [← EReal.coe_add] at hck ⊢
            have := EReal.coe_le_coe_iff.mp hck
            refine haa'.trans ?_
            exact_mod_cast (by linarith : a' < f + m)
          have habs2 : ∀ (v F M Qv : ℕ → EReal) (c : EReal), (∀ k, F k ≠ ⊥) → (∀ k, F k ≠ ⊤) →
              (∀ k, v k = F k + M k) → (∀ k, v k ≤ c) → (∀ k, c ≤ F k + Qv k) → (∀ k, M k ≤ Qv k) →
              Tendsto (fun k => M k - Qv k) atTop (𝓝 0) → Tendsto (fun k => F k + Qv k) atTop (𝓝 c) := by
            intro v F M Qv c hFb hFt hv hvc hcF hMQ hg
            have hfin : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∃ m q : ℝ, M k = m ∧ Qv k = q ∧ -δ < m - q := by
              intro δ hδ
              have hI : Set.Ioi ((-δ : ℝ) : EReal) ∈ 𝓝 (0 : EReal) :=
                Ioi_mem_nhds (by exact_mod_cast (by linarith : -δ < 0))
              filter_upwards [hg hI] with k hk
              simp only [Set.mem_preimage, Set.mem_Ioi] at hk
              have hMk := hMQ k
              revert hk hMk
              generalize M k = A
              generalize Qv k = B
              intro hk hMk
              induction A using EReal.rec with
              | bot => simp at hk
              | top => simp at hMk; subst hMk; simp at hk
              | coe m =>
                induction B using EReal.rec with
                | bot => simp at hMk
                | top => simp at hk
                | coe q =>
                  refine ⟨m, q, rfl, rfl, ?_⟩
                  rw [← EReal.coe_sub] at hk
                  exact_mod_cast hk
            rw [tendsto_order]
            refine ⟨fun a ha => Eventually.of_forall fun k => ha.trans_le (hcF k), fun b hb => ?_⟩
            obtain ⟨k0, m0, q0, hm0, hq0, -⟩ := (hfin 1 one_pos).exists
            have hcb : c ≠ ⊥ := by
              intro h
              have := hvc k0
              rw [h, hv k0, hm0] at this
              lift F k0 to ℝ using ⟨hFt k0, hFb k0⟩ with f0
              exact absurd this (by rw [← EReal.coe_add]; exact EReal.coe_ne_bot _ ∘ le_bot_iff.mp)
            have hct : c ≠ ⊤ := hb.ne_top
            lift c to ℝ using ⟨hct, hcb⟩ with c0
            obtain ⟨b', hcb', hb'b⟩ := EReal.lt_iff_exists_real_btwn.mp hb
            have hδ : 0 < b' - c0 := by
              have := EReal.coe_lt_coe_iff.mp hcb'
              linarith
            filter_upwards [hfin _ hδ] with k ⟨m, q, hm, hq, hmq⟩
            have hvk := hvc k
            rw [hv k, hm] at hvk
            rw [hq]
            lift F k to ℝ using ⟨hFt k, hFb k⟩ with f
            rw [← EReal.coe_add] at hvk ⊢
            have := EReal.coe_le_coe_iff.mp hvk
            refine lt_trans ?_ hb'b
            exact_mod_cast (by linarith : f + q < b')
          have hQ0 : LowerSemicontinuous (D.Q 0 D.first) ∧ ∀ z, D.Q 0 D.first z ≠ ⊥ := by
            unfold TreeModel.Q
            exact hQaux _ 0 (by omega) D.first
          filter_upwards [hpre] with ω hω
          have hs0 := hω 0 (by omega) D.first
          obtain ⟨-, -, h3, -⟩ := hr ω
          have hH := (hH2.2 0 (by omega)).2 D.first
          have hmem : Hist.empty n ∈ Metric.cthickening ε (D.prodSet 0) :=
            Metric.self_subset_cthickening _ (fun i => i.elim0)
          have h3' : ∀ k, (r ω).x (k + 1) 0 D.first ∈ D.feas 0 D.first (Hist.empty n) ∧
              ∀ z ∈ D.feas 0 D.first (Hist.empty n),
                D.f 0 D.first ((Hist.empty n).snoc ((r ω).x (k + 1) 0 D.first)) +
                  (r ω).Qm k 0 D.first ((Hist.empty n).snoc ((r ω).x (k + 1) 0 D.first)) ≤
                D.f 0 D.first ((Hist.empty n).snoc z) + (r ω).Qm k 0 D.first ((Hist.empty n).snoc z) := by
            intro k
            have := h3 k 0 (by omega) D.first
            exact ⟨this.2.1, this.2.2⟩
          have hA1 := fun k => hH.1.1.1 ((Hist.empty n).snoc ((r ω).x (k + 1) 0 D.first))
          have hA2 := fun k => (hH.2.2.1 _ hmem _ (h3' k).1.1).ne
          have hA3 : ∀ k, D.stageVal 0 D.first ((r ω).Qm k 0 D.first) (Hist.empty n) =
              D.f 0 D.first ((Hist.empty n).snoc ((r ω).x (k + 1) 0 D.first)) +
                (r ω).Qm k 0 D.first ((Hist.empty n).snoc ((r ω).x (k + 1) 0 D.first)) :=
            fun k => le_antisymm (iInf₂_le _ (h3' k).1) (le_iInf₂ fun z hz => (h3' k).2 z hz)
          have hA4 : ∀ k, D.stageVal 0 D.first ((r ω).Qm k 0 D.first) (Hist.empty n) ≤ D.Q1 :=
            fun k => iInf₂_mono fun y _ => add_le_add le_rfl (hvalid ω k 0 D.first _ (by omega))
          have hA5 : ∀ k, D.Q1 ≤ D.f 0 D.first ((Hist.empty n).snoc ((r ω).x (k + 1) 0 D.first)) +
              D.Q 0 D.first ((Hist.empty n).snoc ((r ω).x (k + 1) 0 D.first)) :=
            fun k => iInf₂_le _ (h3' k).1
          have hA6 := fun k => hvalid ω k 0 D.first ((Hist.empty n).snoc ((r ω).x (k + 1) 0 D.first)) (by omega)
          have hconvG := habs2 _ _ _ _ D.Q1 hA1 hA2 hA3 hA4 hA5 hA6 hs0
          refine ⟨?_, ?_, ?_⟩
          · intro s hs ν
            rw [← tendsto_add_atTop_iff_nat 1]
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hω s hs ν) tendsto_const_nhds
              (fun k => EReal.sub_le_sub (hmono ω k s ν _ hs) le_rfl)
              (fun k => EReal.sub_nonpos.mpr (hvalid ω (k + 1) s ν _ hs))
          · exact habs _ _ _ _ D.Q1 hA1 hA2 hA3 hA4 hA5 hA6 hs0
          · intro y hy
            have hy' : MapClusterPt y atTop (fun k => (r ω).x (k + 1) 0 D.first) := by
              unfold MapClusterPt at hy ⊢
              have : (fun k => (r ω).x (k + 1) 0 D.first) = (fun k => (r ω).x k 0 D.first) ∘ (fun k => k + 1) := rfl
              rw [this, ← Filter.map_map, Filter.map_add_atTop_eq_nat]
              exact hy
            obtain ⟨ψ, hψ, hlim⟩ := hy'.tendsto_subseq
            have hyf : y ∈ D.feas 0 D.first (Hist.empty n) :=
              (hfeasC 0 D.first (by omega)).mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hlim)
                (Eventually.of_forall fun j => (h3' (ψ j)).1)
            have hsc : Continuous (fun z : EuclideanSpace ℝ (Fin n) => (Hist.empty n).snoc z) :=
              (hsnoc 0).comp (continuous_const.prodMk continuous_id)
            have hGl : LowerSemicontinuous (fun z : EuclideanSpace ℝ (Fin n) =>
                D.f 0 D.first ((Hist.empty n).snoc z) + D.Q 0 D.first ((Hist.empty n).snoc z)) :=
              (hH.1.2.2.comp hsc).add' (hQ0.1.comp hsc)
                fun z => EReal.continuousAt_add (Or.inr (hQ0.2 _)) (Or.inl (hH.1.1.1 _))
            refine ⟨hyf, le_antisymm ?_ (iInf₂_le y hyf)⟩
            by_contra hlt
            rw [not_le] at hlt
            obtain ⟨b, hb1, hb2⟩ := exists_between hlt
            have e1 := (hlim.eventually (hGl y b hb2))
            have e2 := (hconvG.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hb1)
            obtain ⟨j, hj1, hj2⟩ := (e1.and e2).exists
            exact lt_asymm hj1 hj2
