-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P18.finite_constrained_channel_capacity_compact_image
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:23:04.846337+00:00
-- url     : https://prove2.me/submissions/3a6cd3e1-0a24-458c-aae3-27533aed4784

import Definitions.hex_7a.hex_57.Def_QAlgorithms_Papers_Independent_Gap48_P18
import Theorems.hex_dd.hex_72.Thm_BosonicLearn_density_tendsto_of_entrywise
import Theorems.hex_a2.hex_d8.Thm_QAlgorithms_Papers_Independent_Gap48_P18_increasing_union_relatively_compact

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsTraceClass NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Frontier18.P07
  (GeneralizedEnsemble HasFiniteSupport HasAverage constrainedEnsembles averageCoefficients
   ensembleHolevo relativeIntegral extendedRelativeEntropyNats finiteEnsembleCapacity)
open QAlgorithms.Papers.Independent.Gap48.P18

namespace CompactChannelImage

/-! The trace-norm topology gives the usual measure support on countable state spaces. -/

private theorem norm_pair_le {I : Type} (x y : Hilbert I) (i j : I) :
    ‖x i * star (y j)‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) x i)
    (lp.norm_apply_le_norm (by norm_num) y j) (norm_nonneg _) (norm_nonneg _)

private theorem entry_summable {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) (i j : I) :
    Summable (fun n => ‖e.left n i * star (e.right n j)‖) :=
  e.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_pair_le _ _ _ _)

private theorem entry_le_traceSize {I : Type} (X : Matrix I I ℂ) (i j : I) :
    ENNReal.ofReal ‖X i j‖ ≤ traceSize X := by
  apply le_iInf
  intro e
  rw [e.coefficients i j]
  apply ENNReal.ofReal_le_ofReal
  have h := entry_summable e i j
  exact (norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (fun _ => norm_pair_le _ _ _ _) e.summable)

private def zeroExpansion (I : Type) : NuclearExpansion (0 : Matrix I I ℂ) where
  left := 0
  right := 0
  summable := by simp
  coefficients := by simp

private theorem traceSize_zero (I : Type) : traceSize (0 : Matrix I I ℂ) = 0 := by
  apply le_antisymm _ bot_le
  exact (iInf_le _ (zeroExpansion I)).trans_eq (by simp [zeroExpansion])

private def addExpansion {I : Type} {X Y : Matrix I I ℂ}
    (ex : NuclearExpansion X) (ey : NuclearExpansion Y) : NuclearExpansion (X + Y) := by
  let left := Sum.elim ex.left ey.left ∘ Equiv.natSumNatEquivNat.symm
  let right := Sum.elim ex.right ey.right ∘ Equiv.natSumNatEquivNat.symm
  refine ⟨left, right, ?_, ?_⟩
  · exact (Equiv.natSumNatEquivNat.symm.hasSum_iff.mpr
      (HasSum.sum (f := fun k => ‖Sum.elim ex.left ey.left k‖ * ‖Sum.elim ex.right ey.right k‖)
        ex.summable.hasSum ey.summable.hasSum)).summable
  · intro i j
    rw [Matrix.add_apply, ex.coefficients i j, ey.coefficients i j]
    exact (Equiv.natSumNatEquivNat.symm.hasSum_iff.mpr
      (HasSum.sum (f := fun k => Sum.elim ex.left ey.left k i * star (Sum.elim ex.right ey.right k j))
        (entry_summable ex i j).of_norm.hasSum (entry_summable ey i j).of_norm.hasSum)).tsum_eq.symm

private theorem addExpansion_cost {I : Type} {X Y : Matrix I I ℂ}
    (ex : NuclearExpansion X) (ey : NuclearExpansion Y) :
    (∑' n, ‖(addExpansion ex ey).left n‖ * ‖(addExpansion ex ey).right n‖) =
      (∑' n, ‖ex.left n‖ * ‖ex.right n‖) + (∑' n, ‖ey.left n‖ * ‖ey.right n‖) := by
  exact (Equiv.natSumNatEquivNat.symm.hasSum_iff.mpr
    (HasSum.sum (f := fun k => ‖Sum.elim ex.left ey.left k‖ * ‖Sum.elim ex.right ey.right k‖)
      ex.summable.hasSum ey.summable.hasSum)).tsum_eq

private theorem traceSize_add {I : Type} (X Y : Matrix I I ℂ) :
    traceSize (X + Y) ≤ traceSize X + traceSize Y := by
  unfold traceSize
  rw [ENNReal.iInf_add]
  refine le_iInf fun ex => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ey => ?_
  refine (iInf_le _ (addExpansion ex ey)).trans_eq ?_
  rw [addExpansion_cost, ENNReal.ofReal_add (tsum_nonneg fun _ => by positivity)
    (tsum_nonneg fun _ => by positivity)]

private theorem stateCoefficients_continuous {I : Type} (i j : I) :
    Continuous (fun X : State I => X.coefficients i j) := by
  rw [continuous_iff_continuousAt]
  intro X
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let U : Set (State I) := {Y | traceSize (Y.coefficients - X.coefficients) < ENNReal.ofReal ε}
  have ho : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem ⟨X, ε, hε, rfl⟩
  have hm : X ∈ U := by
    change traceSize (X.coefficients - X.coefficients) < _
    simpa [traceSize_zero] using ENNReal.ofReal_pos.mpr hε
  filter_upwards [ho.mem_nhds hm] with Y hY
  rw [dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((entry_le_traceSize _ i j).trans_lt hY)

private theorem state_induced {I : Type} [Countable I] :
    (inferInstance : TopologicalSpace (State I)) = TopologicalSpace.induced State.coefficients inferInstance := by
  apply le_antisymm
  · exact continuous_iff_le_induced.mp
      (continuous_pi fun i => continuous_pi fun j => stateCoefficients_continuous i j)
  · let original : TopologicalSpace (State I) := inferInstance
    let coefficientTopology := TopologicalSpace.induced (State.coefficients : State I → Matrix I I ℂ) inferInstance
    change coefficientTopology ≤ original
    apply le_generateFrom
    rintro _ ⟨rho, r, hr, rfl⟩
    let : TopologicalSpace (State I) := coefficientTopology
    let : FirstCountableTopology (State I) :=
      TopologicalSpace.firstCountableTopology_induced (State I) (I → I → ℂ) State.coefficients
    rw [← isClosed_compl_iff]
    apply IsSeqClosed.isClosed
    intro seq sigma hmem hseq
    by_contra! hsig
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hsig
    have hcoeff := (continuous_induced_dom : Continuous (State.coefficients : State I → Matrix I I ℂ)).continuousAt.tendsto.comp hseq
    have htrace := BosonicLearn.density_tendsto_of_entrywise (fun n => (seq n).coefficients)
      sigma.coefficients (fun n => (seq n).density) sigma.density
      (fun i j => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hcoeff i)) j)
    have hsum := htrace.add (tendsto_const_nhds (x := traceSize (sigma.coefficients - rho.coefficients)))
    simp only [zero_add] at hsum
    obtain ⟨n, hn⟩ := (hsum.eventually_lt_const hsig).exists
    apply hmem n
    change traceSize ((seq n).coefficients - rho.coefficients) < ENNReal.ofReal r
    rw [← sub_add_sub_cancel (seq n).coefficients sigma.coefficients rho.coefficients]
    exact (traceSize_add _ _).trans_lt hn

private theorem state_secondCountable {I : Type} [Countable I] : SecondCountableTopology (State I) := by
  have h : @SecondCountableTopology (State I)
      (TopologicalSpace.induced (Y := I → I → ℂ) State.coefficients inferInstance) :=
    TopologicalSpace.secondCountableTopology_induced (State I) (I → I → ℂ) State.coefficients
  exact Eq.mp (congrArg (@SecondCountableTopology (State I)) (state_induced (I := I)).symm) h

private theorem state_t1 {I : Type} [Countable I] : T1Space (State I) := by
  have hinj : Function.Injective (State.coefficients : State I → Matrix I I ℂ) := by
    intro x y h
    cases x
    cases y
    cases h
    rfl
  exact (show Topology.IsEmbedding (State.coefficients : State I → Matrix I I ℂ) from
    ⟨⟨state_induced⟩, hinj⟩).t1Space

/-! Channel linearity on finite sums of trace-class coefficients. -/

private theorem traceClass_smul {I : Type} {X : Matrix I I ℂ}
    (hX : IsTraceClass X) (c : ℂ) : IsTraceClass (c • X) := by
  obtain ⟨e⟩ := hX
  refine ⟨⟨fun n => c • e.left n, e.right, ?_, ?_⟩⟩
  · simpa only [norm_smul, mul_assoc] using e.summable.mul_left ‖c‖
  · intro i j
    rw [Matrix.smul_apply, e.coefficients i j, smul_eq_mul, ← tsum_mul_left]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem sum_traceClass {I K : Type} (X : K → Matrix I I ℂ)
    (hX : ∀ k, IsTraceClass (X k)) (s : Finset K) : IsTraceClass (∑ k ∈ s, X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.sum_empty (f := X)).symm ▸ ⟨zeroExpansion I⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨ex⟩ := hX k
    obtain ⟨ey⟩ := ih
    exact ⟨addExpansion ex ey⟩

private theorem channel_map_sum {I J K : Type} (Phi : StateChannel I J)
    (X : K → Matrix I I ℂ) (hX : ∀ k, IsTraceClass (X k)) (s : Finset K) :
    Phi.map (∑ k ∈ s, X k) = ∑ k ∈ s, Phi.map (X k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Phi.channel.2.2.1 0 (0 : Matrix I I ℂ) ⟨zeroExpansion I⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Phi.channel.2.1 _ _ (hX k)
      (sum_traceClass X hX s), ih]

private theorem real_smul_eq_complex_smul {I : Type} (r : ℝ) (X : Matrix I I ℂ) :
    r • X = (r : ℂ) • X := by
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem map_weighted_coefficients {I J K : Type} [Fintype K]
    (Phi : StateChannel I J) (x : K → State I) (w : K → ℝ≥0) :
    Phi.map (∑ k, (w k : ℝ) • (x k).coefficients) =
      ∑ k, (w k : ℝ) • (Phi.action (x k)).coefficients := by
  simp_rw [real_smul_eq_complex_smul]
  rw [channel_map_sum Phi _ (fun k => traceClass_smul (x k).density.1 _) _]
  simp_rw [Phi.channel.2.2.1 _ _ (State.density (x _)).1, Phi.action_eq]

/-! Finite ensembles as sums of weighted point masses. -/

private def atomicLaw {I K : Type} [Fintype K] (x : K → State I) (w : K → ℝ≥0) :
    Measure (State I) := ∑ k, (w k : ℝ≥0∞) • Measure.dirac (x k)

private theorem atomicLaw_univ {I K : Type} [Fintype K] (x : K → State I) (w : K → ℝ≥0) :
    atomicLaw x w Set.univ = ∑ k, (w k : ℝ≥0∞) := by
  simp [atomicLaw, Measure.finsetSum_apply, Measure.smul_apply]

private theorem atomicLaw_support {I K : Type} [Fintype K] [Countable I]
    (x : K → State I) (w : K → ℝ≥0) : (atomicLaw x w).support ⊆ Set.range x := by
  let := state_t1 (I := I)
  apply Measure.support_subset_of_isClosed (Set.finite_range _).isClosed
  change ∀ᵐ y ∂atomicLaw x w, y ∈ Set.range x
  unfold atomicLaw
  rw [ae_finsetSum_measure_iff]
  intro k _
  exact Measure.ae_smul_measure (by simp) _

private theorem integrable_atom {I K : Type} [Countable I] (x : K → State I) (w : K → ℝ≥0)
    (f : State I → ℂ) (k : K) : Integrable f ((w k : ℝ≥0∞) • Measure.dirac (x k)) := by
  let := state_t1 (I := I)
  exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top

private theorem atomicLaw_integral {I K : Type} [Fintype K] [Countable I]
    (x : K → State I) (w : K → ℝ≥0) (f : State I → ℂ) :
    ∫ y, f y ∂atomicLaw x w = ∑ k, (w k : ℝ) • f (x k) := by
  let := state_t1 (I := I)
  rw [atomicLaw, integral_finsetSum_measure (fun k _ => integrable_atom x w f k)]
  simp [NNReal.smul_def]

private theorem atomicLaw_lintegral {I K : Type} [Fintype K] [Countable I]
    (x : K → State I) (w : K → ℝ≥0) (f : State I → ℝ≥0∞) :
    ∫⁻ y, f y ∂atomicLaw x w = ∑ k, (w k : ℝ≥0∞) * f (x k) := by
  let := state_t1 (I := I)
  rw [atomicLaw, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private theorem mean_atomicLaw {I K : Type} [Fintype K] [Countable I]
    (x : K → State I) (w : K → ℝ≥0) :
    meanCoefficients (atomicLaw x w) = ∑ k, (w k : ℝ) • (x k).coefficients := by
  ext i j
  simpa only [meanCoefficients, Matrix.sum_apply, Matrix.smul_apply] using
    atomicLaw_integral x w (fun z => z.coefficients i j)

/-- Lift the finitely many output atoms to input states in the constraint set. -/
private theorem outputCapacity_le {I J : Type} [Countable I] [Countable J]
    (Phi : StateChannel I J) (A : Set (State I)) (hconvex : CoefficientConvexStates A) :
    setChiCapacity (Phi.action '' A) ≤ finiteEnsembleCapacity Phi.map A := by
  classical
  let := state_secondCountable (I := J)
  let := state_t1 (I := J)
  refine iSup_le fun ⟨mu, hfinite, hon⟩ => ?_
  let m : Measure (State J) := mu
  let s := hfinite.toFinset
  have hs : (s : Set (State J)) = m.support := hfinite.coe_toFinset
  have hpreimage (y : s) : ∃ x ∈ A, Phi.action x = y.val :=
    hon (by rw [← hs]; exact y.property)
  choose x hx himage using hpreimage
  let y : s → State J := Subtype.val
  have haction (k : s) : Phi.action (x k) = y k := himage k
  let w (k : s) := (m {y k}).toNNReal
  have hweight (k : s) : (w k : ℝ≥0∞) = m {y k} :=
    ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hm : m = atomicLaw y w := by
    rw [atomicLaw]
    simp_rw [hweight]
    calc
      m = ∑ z ∈ s, m {z} • Measure.dirac z := by
        apply Measure.ae_mem_finset_iff.mp
        change (s : Set (State J)) ∈ ae m
        rw [hs]
        exact m.support_mem_ae
      _ = ∑ k : s, m {y k} • Measure.dirac (y k) :=
        (Finset.sum_coe_sort s (fun z => m {z} • Measure.dirac z)).symm
  have hw : ∑ k, w k = 1 := by
    apply ENNReal.coe_injective
    rw [ENNReal.ofNNReal_finsetSum, ENNReal.coe_one, ← atomicLaw_univ y, ← hm]
    exact measure_univ
  have hwReal : ∑ k, (w k : ℝ) = 1 := by
    exact_mod_cast hw
  let nu : GeneralizedEnsemble I := ⟨atomicLaw x w, ⟨by rw [atomicLaw_univ, ← ENNReal.ofNNReal_finsetSum, hw, ENNReal.coe_one]⟩⟩
  have hnu : HasFiniteSupport nu := (Set.finite_range _).subset (atomicLaw_support x w)
  obtain ⟨rho, hrho, hcoeff⟩ : (∑ k, (w k : ℝ) • (x k).coefficients) ∈ State.coefficients '' A :=
    hconvex.sum_mem (t := Finset.univ) (fun k _ => (w k).property) hwReal
      (fun k _ => ⟨x k, hx k, rfl⟩)
  have hmean : averageCoefficients nu = ∑ k, (w k : ℝ) • (x k).coefficients := mean_atomicLaw x w
  have hnuA : nu ∈ constrainedEnsembles A := by
    refine ⟨rho, hrho, fun i j => ⟨?_, ?_⟩⟩
    · exact integrable_finsetSum_measure.2 fun k _ => integrable_atom x w (fun z => z.coefficients i j) k
    · exact congrFun (congrFun (hcoeff.trans hmean.symm) i) j
  have hmapMean : Phi.map (averageCoefficients nu) = meanCoefficients m := by
    rw [hmean, map_weighted_coefficients Phi, hm, mean_atomicLaw]
    simp only [haction]
  have hHolevo : measureHolevo m = ensembleHolevo Phi.map nu := by
    let outputInfo (z : State J) := extendedRelativeEntropyNats z.coefficients (meanCoefficients m)
    unfold measureHolevo ensembleHolevo relativeIntegral
    simp_rw [hmapMean, ← Phi.action_eq]
    change (∫⁻ z, outputInfo z ∂m) = ∫⁻ z, outputInfo (Phi.action z) ∂atomicLaw x w
    calc
      _ = ∫⁻ z, outputInfo z ∂atomicLaw y w :=
        congrArg (fun law : Measure (State J) => ∫⁻ z, outputInfo z ∂law) hm
      _ = _ := by
        rw [atomicLaw_lintegral, atomicLaw_lintegral]
        simp only [haction]
  change measureHolevo m ≤ finiteEnsembleCapacity Phi.map A
  rw [hHolevo]
  exact le_iSup (fun law : {law : GeneralizedEnsemble I // HasFiniteSupport law ∧ law ∈ constrainedEnsembles A} =>
    ensembleHolevo Phi.map law.val) ⟨nu, hnu, hnuA⟩

end CompactChannelImage

theorem solution {I J : Type}
    [Countable I] [Countable J] [Nonempty I] [Nonempty J]
    (Phi : StateChannel I J) (A : Set (State I))
    (hconvex : CoefficientConvexStates A)
    (hfinite : finiteEnsembleCapacity Phi.map A < ⊤) :
    IsCompact (closure (Phi.action '' A)) := by
  have hcap := CompactChannelImage.outputCapacity_le Phi A hconvex
  simpa only [Set.iUnion_const] using
    increasing_union_relatively_compact (fun _ => Phi.action '' A)
      (fun _ => Set.Subset.rfl) (finiteEnsembleCapacity Phi.map A) hfinite (fun _ => hcap)
