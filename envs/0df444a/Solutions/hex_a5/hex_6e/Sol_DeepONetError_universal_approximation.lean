-- Prove2me | solution 1 for DeepONetError.universal_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:15:28.566887+00:00
-- url     : https://prove2.me/submissions/70e7ffbd-34da-49eb-b742-bea8123a57f0

import Mathlib
import Definitions.hex_fb.hex_8e.Def_DeepONetError_Basic

open MeasureTheory

namespace DeepONetError

theorem _root_.solution {d n : ℕ} (Dset : Set (Fin d → ℝ)) [CompactSpace Dset] [Nonempty Dset]
    (U : Set (Fin n → ℝ)) (hU : IsCompact U)
    [MeasurableSpace C(Dset, ℝ)] [BorelSpace C(Dset, ℝ)] [MeasurableSpace (L2 U)] [BorelSpace (L2 U)]
    (mu : Measure C(Dset, ℝ)) [IsProbabilityMeasure mu] (G : C(Dset, ℝ) → L2 U)
    (hG : Measurable G) (hG2 : (∫⁻ u, ‖G u‖ₑ ^ 2 ∂mu) < ⊤) (eps : ℝ) (heps : 0 < eps) :
    ∃ (m p : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ p) (x : Fin m → Dset) (Apx : ReLUNet m p)
      (trunk : ReLUNet n (p + 1)),
      totalErr mu G (deepONet U x Apx trunk) < ENNReal.ofReal eps := by
  classical
  obtain ⟨sensors, hdense⟩ := TopologicalSpace.exists_dense_seq Dset
  let sample := fun (u : C(Dset, ℝ)) (i : ℕ) => u (sensors i)
  have hsample : MeasurableEmbedding sample := by
    apply Continuous.measurableEmbedding (continuous_pi (fun i => continuous_eval_const (sensors i)))
    intro u v h
    exact DFunLike.coe_injective (hdense.equalizer u.continuous v.continuous h)
  have approxSets {X I : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
      (E : X → I → ℝ) (hE : MeasurableEmbedding E)
      (S : Set X) (hS : MeasurableSet S) (δ : ENNReal) (hδ : 0 < δ) :
      ∃ T ∈ generateSetAlgebra {T | ∃ i r, T = {x | E x i ≤ r}},
        ν (symmDiff T S) < δ := by
    let B : Set (Set X) := {T | ∃ i r, T = {x | E x i ≤ r}}
    have hgen : MeasurableSpace.generateFrom B = ‹MeasurableSpace X› := by
      apply le_antisymm
      · apply MeasurableSpace.generateFrom_le
        rintro _ ⟨i,r,rfl⟩
        exact measurableSet_le ((measurable_pi_apply i).comp hE.measurable) measurable_const
      · rw [← hE.comap_eq]
        change MeasurableSpace.comap E MeasurableSpace.pi ≤ _
        rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
        apply iSup_le
        intro i
        rw [MeasurableSpace.comap_comp]
        change MeasurableSpace.comap _ (borel ℝ) ≤ _
        rw [borel_eq_generateFrom_Iic ℝ,
          MeasurableSpace.comap_generateFrom]
        apply MeasurableSpace.generateFrom_mono
        rintro _ ⟨_, ⟨r,rfl⟩,rfl⟩
        exact ⟨i,r,rfl⟩
    have ha : IsSetAlgebra (generateSetAlgebra B) := isSetAlgebra_generateSetAlgebra
    apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing ha.isSetRing _ _ hS hδ
    · exact ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr ha.univ_mem, by simp⟩
    · simpa using hgen.symm
  have finiteTests {X I : Type} (E : X → I → ℝ) {S : Set X}
      (hS : S ∈ generateSetAlgebra {T | ∃ i r, T = {x | E x i ≤ r}}) :
      ∃ F : Finset (I × ℝ), ∀ x y,
        (∀ q ∈ F, (E x q.1 ≤ q.2 ↔ E y q.1 ≤ q.2)) → (x ∈ S ↔ y ∈ S) := by
    induction hS with
    | base S h =>
      obtain ⟨i,r,rfl⟩ := h
      exact ⟨{(i,r)}, fun x y hx => hx (i,r) (by simp)⟩
    | empty => exact ⟨∅, fun _ _ _ => Iff.rfl⟩
    | compl S _ ih =>
      obtain ⟨F,hF⟩ := ih
      exact ⟨F, fun x y h => not_congr (hF x y h)⟩
    | union S T _ _ ih jh =>
      obtain ⟨F,hF⟩ := ih
      obtain ⟨J,hJ⟩ := jh
      refine ⟨F ∪ J, fun x y h => or_congr (hF x y ?_) (hJ x y ?_)⟩
      · exact fun q hq => h q (Finset.mem_union_left _ hq)
      · exact fun q hq => h q (Finset.mem_union_right _ hq)
  have finiteSensorApprox {X I : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
      (E : X → I → ℝ) (hE : MeasurableEmbedding E) (S : Set X) (hS : MeasurableSet S)
      (δ : ENNReal) (hδ : 0 < δ) :
      ∃ (F : Finset (I × ℝ)) (label : (F → Bool) → Bool),
        ν (symmDiff {x | label (fun q => decide (E x q.val.1 ≤ q.val.2)) = true} S) < δ := by
    obtain ⟨T,hT,he⟩ := approxSets ν E hE S hS δ hδ
    obtain ⟨F,hF⟩ := finiteTests E hT
    let bits := fun (x : X) (q : F) => decide (E x q.val.1 ≤ q.val.2)
    refine ⟨F, fun b => decide (∃ x ∈ T, bits x = b), ?_⟩
    suffices h : {x | decide (∃ y ∈ T, bits y = bits x) = true} = T by
      change ν (symmDiff {x | decide (∃ y ∈ T, bits y = bits x) = true} S) < δ
      rwa [h]
    ext x
    simp only [Set.mem_setOf_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨y,hy,e⟩
      apply (hF y x ?_).mp hy
      intro q hq
      have hh := congrFun e (⟨q,hq⟩ : F)
      simpa [bits] using hh
    · exact fun hx => ⟨x,hx,rfl⟩
  have classify {X I J : Type} [MeasurableSpace X] [Fintype J] [Nonempty J]
      (ν : Measure X) [IsFiniteMeasure ν] (E : X → I → ℝ) (hE : MeasurableEmbedding E)
      (c : X → J) (hc : ∀ j, MeasurableSet {x | c x = j}) :
      ∃ (F : ℕ → Finset (I × ℝ)) (label : (k : ℕ) → (F k → Bool) → J),
        ∀ᵐ x ∂ν, ∀ᶠ k : ℕ in Filter.atTop,
          label k (fun q => decide (E x q.val.1 ≤ q.val.2)) = c x := by
    let δ (k : ℕ) : ENNReal := (2 : ENNReal)⁻¹ ^ k
    choose F ℓ hℓ using (fun (k : ℕ) (j : J) => finiteSensorApprox ν E hE _ (hc j)
      (δ k) (pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))))
    let good (k : ℕ) (j : J) (x : X) := ℓ k j (fun q => decide (E x q.val.1 ≤ q.val.2))
    have he (j : J) : ∀ᵐ x ∂ν, ∀ᶠ k : ℕ in Filter.atTop, (good k j x = true ↔ c x = j) := by
      have hb : (∑' k, ν (symmDiff {x | good k j x = true} {x | c x = j})) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun k => (hℓ k j).le))
        simpa only [δ, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
      filter_upwards [ae_eventually_notMem hb] with x hx
      filter_upwards [hx] with k hk
      simpa [Set.mem_symmDiff, not_or, not_and, iff_iff_implies_and_implies] using hk
    let allF (k : ℕ) := Finset.univ.biUnion (F k)
    let castQ {k : ℕ} {j : J} (q : F k j) : allF k :=
      ⟨q.val, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, q.property⟩⟩
    let pick (p : J → Prop) := if h : ∃ j, p j then h.choose else Classical.ofNonempty
    refine ⟨allF, fun k b => pick (fun j => ℓ k j (fun q => b (castQ q)) = true), ?_⟩
    filter_upwards [Filter.eventually_all.mpr he] with x hx
    filter_upwards [Filter.eventually_all.mpr hx] with k hk
    change pick (fun j => good k j x = true) = c x
    have hex : ∃ j, good k j x = true := ⟨c x, (hk _).2 rfl⟩
    exact (by simpa [pick, hex] using ((hk hex.choose).1 hex.choose_spec).symm)
  have twoHidden (a b c e : ℕ) (W₀ : Matrix (Fin b) (Fin a) ℝ)
      (W₁ : Matrix (Fin c) (Fin b) ℝ) (W₂ : Matrix (Fin e) (Fin c) ℝ)
      (b₀ : Fin b → ℝ) (b₁ : Fin c → ℝ) (b₂ : Fin e → ℝ) :
      ∃ N : ReLUNet a e, ∀ z i, N.eval z i =
        W₂.mulVec (fun j => relu (W₁.mulVec (fun k => relu (W₀.mulVec z k + b₀ k)) j + b₁ j)) i + b₂ i := by
    let widths : ℕ → ℕ
      | 0 => a
      | 1 => b
      | 2 => c
      | _ + 3 => e
    let weights : (k : ℕ) → Matrix (Fin (widths (k+1))) (Fin (widths k)) ℝ
      | 0 => W₀
      | 1 => W₁
      | 2 => W₂
      | _ + 3 => 0
    let biases : (k : ℕ) → Fin (widths (k+1)) → ℝ
      | 0 => b₀
      | 1 => b₁
      | 2 => b₂
      | _ + 3 => 0
    exact ⟨⟨2, by decide, widths, rfl, rfl, weights, biases⟩, fun _ _ => rfl⟩
  have twoHiddenSum {a e : ℕ} {H J : Type} [Fintype H] [Fintype J]
      (W : H → Fin a → ℝ) (V : J → H → ℝ) (P : Fin e → J → ℝ)
      (b : H → ℝ) (c : J → ℝ) :
      ∃ N : ReLUNet a e, ∀ z i, N.eval z i =
        ∑ j, P i j * relu ((∑ h, V j h * relu ((∑ t, W h t * z t) + b h)) + c j) := by
    let f := (Fintype.equivFin H).symm
    let g := (Fintype.equivFin J).symm
    obtain ⟨N,hN⟩ := twoHidden a _ _ e (fun h => W (f h)) (fun j h => V (g j) (f h))
      (fun i j => P i (g j)) (b ∘ f) (c ∘ g) 0
    refine ⟨N, fun z i => ?_⟩
    rw [hN]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, add_zero, Function.comp_apply]
    rw [← g.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [← f.sum_comp (fun h => V (g j) h * relu ((∑ t, W h t * z t) + b h))]
  let violation (k : ℕ) (v : ℝ) (b : Bool) : ℝ :=
    relu (if b then k * v else 1 - k * v)
  have violationEventually (v : ℝ) : ∀ᶠ k : ℕ in Filter.atTop, ∀ b : Bool,
      (b = decide (v ≤ 0) → violation k v b = 0) ∧
      (b ≠ decide (v ≤ 0) → 1 ≤ violation k v b) := by
    by_cases hv : v ≤ 0
    · apply Filter.Eventually.of_forall
      intro k b
      have hk : (k : ℝ) * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv
      cases b <;> simp [violation, relu, hv, max_eq_right hk, max_eq_left (show 0 ≤ 1 - (k : ℝ) * v by linarith)] <;> linarith
    · obtain ⟨K,hK⟩ := exists_nat_ge (1 / v)
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      have hk' : 1 ≤ (k : ℝ) * v := (div_le_iff₀ (lt_of_not_ge hv)).mp
        (hK.trans (by exact_mod_cast hk))
      intro b
      cases b <;> simp [violation, relu, hv, max_eq_left (show 0 ≤ (k : ℝ) * v by linarith), max_eq_right (show 1 - (k : ℝ) * v ≤ 0 by linarith)] <;> linarith
  let gate {H : Type} [Fintype H] (k : ℕ) (v : H → ℝ) (b : H → Bool) :=
    relu (1 - ∑ h, violation k (v h) (b h))
  have gateEventually {H : Type} [Fintype H] (v : H → ℝ) :
      ∀ᶠ k : ℕ in Filter.atTop, ∀ b, gate k v b =
        if b = (fun h => decide (v h ≤ 0)) then 1 else 0 := by
    filter_upwards [Filter.eventually_all.mpr (fun h => violationEventually (v h))] with k hk
    intro b
    split_ifs with hb
    · subst b
      simp [gate, fun h => (hk h _).1 rfl, relu]
    · obtain ⟨h,hh⟩ := Function.ne_iff.mp hb
      have hle := (hk h (b h)).2 hh
      have hsum := Finset.single_le_sum (f := fun j => violation k (v j) (b j))
        (fun j _ => le_max_right _ _) (Finset.mem_univ h)
      exact max_eq_right (sub_nonpos.mpr (hle.trans hsum))
  have gateNet {a e : ℕ} {H : Type} [Fintype H] (coord : H → Fin a) (r : H → ℝ)
      (label : Fin e → (H → Bool) → ℝ) (k : ℕ) :
      ∃ N : ReLUNet a e, ∀ z i, N.eval z i =
        ∑ b, label i b * gate k (fun h => z (coord h) - r h) b := by
    let slope (q : H × Bool) : ℝ := if q.2 then k else -(k : ℝ)
    let W (q : H × Bool) (i : Fin a) := if i = coord q.1 then slope q else 0
    let bias (q : H × Bool) := (if q.2 then 0 else 1) - slope q * r q.1
    let V (b : H → Bool) (q : H × Bool) : ℝ := if q.2 = b q.1 then -1 else 0
    obtain ⟨N,hN⟩ := twoHiddenSum W V label bias (fun _ => 1)
    refine ⟨N, fun z i => ?_⟩
    rw [hN]
    have hv (q : H × Bool) : relu ((∑ t, W q t * z t) + bias q) =
        violation k (z (coord q.1) - r q.1) q.2 := by
      simp only [W, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      congr 1
      cases q with
      | mk h b => cases b <;> simp [violation, bias, slope] <;> ring
    simp_rw [hv]
    apply Finset.sum_congr rfl
    intro b _
    congr 2
    rw [Fintype.sum_prod_type]
    simp [V, ite_mul, gate, ← Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  have lookupNet {a e : ℕ} {H : Type} [Fintype H] (coord : H → Fin a) (r : H → ℝ)
      (label : Fin e → (H → Bool) → ℝ) :
      ∃ seq : ℕ → ReLUNet a e,
        (∀ z, ∀ᶠ k : ℕ in Filter.atTop, ∀ i, (seq k).eval z i =
          label i (fun h => decide (z (coord h) ≤ r h))) ∧
        ∀ k z i, ‖(seq k).eval z i‖ ≤ ∑ b, ‖label i b‖ := by
    choose seq hseq using gateNet coord r label
    refine ⟨seq, ?_, ?_⟩
    · intro z
      filter_upwards [gateEventually (fun h => z (coord h) - r h)] with k hk
      intro i
      simp [hseq, hk, sub_nonpos, mul_ite]
    · intro k z i
      rw [hseq]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b _
      have hv : 0 ≤ ∑ h, violation k (z (coord h) - r h) (b h) :=
        Finset.sum_nonneg (fun _ _ => le_max_right _ _)
      have hg : ‖gate k (fun h => z (coord h) - r h) b‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) zero_le_one
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hg
  have L2eventual {X Y : Type} [MeasurableSpace X] [NormedAddCommGroup Y]
      (ν : Measure X) [IsFiniteMeasure ν] (f : X → Y) (fs : ℕ → X → Y)
      (hf : AEStronglyMeasurable f ν) (hfs : ∀ k, AEStronglyMeasurable (fs k) ν)
      (B : ℝ) (hb : ∀ k x, ‖f x - fs k x‖ ≤ B)
      (he : ∀ᵐ x ∂ν, ∀ᶠ k : ℕ in Filter.atTop, fs k x = f x) :
      Filter.Tendsto (fun k => eLpNorm (f - fs k) 2 ν) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun k => ∫⁻ x, ‖f x - fs k x‖ₑ ^ 2 ∂ν)
        Filter.atTop (nhds 0) := by
      have hh := tendsto_lintegral_of_dominated_convergence' (μ := ν)
        (F := fun k x => ‖f x - fs k x‖ₑ ^ 2) (f := fun _ => 0)
        (fun _ => (ENNReal.ofReal B)^2)
        (fun k => ((hf.sub (hfs k)).enorm.pow_const 2)) (fun k =>
          Filter.Eventually.of_forall (fun x => pow_le_pow_left' (by
            simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hb k x)) 2))
        (by simp; finiteness) (he.mono (fun x hx =>
          tendsto_const_nhds.congr' (hx.mono (fun k hk => by simp [hk]))))
      simpa using hh
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤)]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Pi.sub_apply]
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1:ℝ)/2)] using ht.ennrpow_const ((1:ℝ)/2)
  have evalCont {a b : ℕ} (N : ReLUNet a b) : Continuous N.eval := by
    have h : ∀ k i, Continuous (fun z => N.hidden z k i) := by
      intro k
      induction k with
      | zero => exact fun i => continuous_apply _
      | succ k ih =>
        intro i
        simp only [ReLUNet.hidden, relu, Matrix.mulVec, dotProduct]
        fun_prop
    apply continuous_pi
    intro i
    simp only [ReLUNet.eval, Matrix.mulVec, dotProduct]
    fun_prop
  have netCont {m p : ℕ} (x : Fin m → Dset) (A : ReLUNet m p)
      (T : ReLUNet n (p+1)) : Continuous (deepONet U x A T) := by
    have hc : Continuous (fun u : C(Dset, ℝ) => A.eval (fun j => u (x j))) :=
      (evalCont A).comp (continuous_pi (fun j => continuous_eval_const (x j)))
    unfold deepONet trunkRec
    apply Continuous.add continuous_const
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp hc).smul continuous_const
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : Fact ((2 : ENNReal) < ⊤) := ⟨by norm_num⟩
  have splitErr {X Y : Type} [MeasurableSpace X] [NormedAddCommGroup Y]
      (ν : Measure X) {f g h : X → Y} (hf : AEStronglyMeasurable f ν)
      (hg : AEStronglyMeasurable g ν) (hh : AEStronglyMeasurable h ν)
      {η : ℝ} (hη : 0 < η) (h₁ : eLpNorm (f-g) 2 ν < ENNReal.ofReal (η/2))
      (h₂ : eLpNorm (g-h) 2 ν < ENNReal.ofReal (η/2)) :
      eLpNorm (f-h) 2 ν < ENNReal.ofReal η := by
    rw [show f-h = (f-g)+(g-h) by abel]
    apply lt_of_le_of_lt (eLpNorm_add_le (hf.sub hg) (hg.sub hh) (by norm_num))
    simpa [← ENNReal.ofReal_add (show 0 ≤ η/2 by positivity) (show 0 ≤ η/2 by positivity),
      add_halves] using ENNReal.add_lt_add h₁ h₂
  have finiteApprox {X I J Y : Type} [MeasurableSpace X] [Fintype J] [Nonempty J]
      [MeasurableSpace J] [MeasurableSingletonClass J]
      [NormedAddCommGroup Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
      (ν : Measure X) [IsFiniteMeasure ν] (E : X → I → ℝ) (hE : MeasurableEmbedding E)
      (c : X → J) (hc : Measurable c) {e : ℕ}
      (v : J → Fin e → ℝ) (R : (Fin e → ℝ) → Y) (hR : Continuous R)
      (η : ℝ) (hη : 0 < η) :
      ∃ F : Finset (I × ℝ), ∀ (a : ℕ) (coord : F → Fin a) (enc : X → Fin a → ℝ),
        Measurable enc → (∀ x q, enc x (coord q) = E x q.val.1) →
        ∃ N : ReLUNet a e, eLpNorm ((fun x => R (v (c x))) -
          (fun x => R (N.eval (enc x)))) 2 ν < ENNReal.ofReal η := by
    obtain ⟨F, lab, hlab⟩ := classify ν E hE c (fun j => hc (measurableSet_singleton j))
    let bits (k : ℕ) (x : X) (q : F k) := decide (E x q.val.1 ≤ q.val.2)
    have hm (k : ℕ) : Measurable (bits k) := by
      apply measurable_pi_lambda
      intro q
      apply measurable_to_bool
      simpa [bits, Set.preimage, Set.mem_singleton_iff] using
        (measurableSet_le ((measurable_pi_apply q.val.1).comp hE.measurable) (measurable_const (a := q.val.2)))
    let g (k : ℕ) (x : X) := R (v (lab k (bits k x)))
    have hg (k : ℕ) : Measurable (g k) := (measurable_of_finite (fun b => R (v (lab k b)))).comp (hm k)
    have hf : Measurable (fun x => R (v (c x))) := (measurable_of_finite (fun j => R (v j))).comp hc
    let B := ∑ j, ‖R (v j)‖
    have hB (j : J) : ‖R (v j)‖ ≤ B := Finset.single_le_sum (fun i _ => norm_nonneg (R (v i))) (Finset.mem_univ j)
    have ht := L2eventual ν _ g hf.aestronglyMeasurable (fun k => (hg k).aestronglyMeasurable)
      (B+B) (fun k x => (norm_sub_le _ _).trans (add_le_add (hB _) (hB _)))
      (hlab.mono fun x hx => hx.mono fun k hk => congrArg (fun j => R (v j)) hk)
    have hpos := ENNReal.ofReal_pos.mpr (show 0 < η/2 by positivity)
    obtain ⟨k,hk⟩ := (ht.eventually_lt_const hpos).exists
    refine ⟨F k, fun a coord enc henc he => ?_⟩
    let P (i : Fin e) (b : F k → Bool) := v (lab k b) i
    obtain ⟨seq,hs,hb⟩ := lookupNet coord (fun q => q.val.2) P
    let M (i : Fin e) := ∑ b, ‖P i b‖
    obtain ⟨D,hD⟩ := (isCompact_Icc (α := Fin e → ℝ) (a := -M) (b := M)).bddAbove_image hR.norm.continuousOn
    have hbound (t x) : ‖R ((seq t).eval (enc x))‖ ≤ D := by
      apply hD
      refine ⟨(seq t).eval (enc x), ⟨?_,?_⟩,rfl⟩
      · intro i
        convert (abs_le.mp (hb t (enc x) i)).1 using 1 <;> dsimp [M] <;> congr 3 <;> exact Subsingleton.elim _ _
      · intro i
        convert (abs_le.mp (hb t (enc x) i)).2 using 1 <;> dsimp [M] <;> congr 3 <;> exact Subsingleton.elim _ _
    have hn (t : ℕ) : Measurable (fun x => R ((seq t).eval (enc x))) :=
      hR.measurable.comp ((evalCont _).measurable.comp henc)
    have hlim := L2eventual ν (g k) _ (hg k).aestronglyMeasurable (fun t => (hn t).aestronglyMeasurable)
      (B+D) (fun t x => (norm_sub_le _ _).trans (add_le_add (hB _) (hbound t x)))
      (Filter.Eventually.of_forall (fun x => (hs (enc x)).mono fun t ht => by
        have hv : (seq t).eval (enc x) = v (lab k (bits k x)) := by
          funext i
          simpa [P, bits, he] using ht i
        exact congrArg R hv))
    obtain ⟨t,ht'⟩ := (hlim.eventually_lt_const hpos).exists
    exact ⟨seq t, splitErr ν hf.aestronglyMeasurable (hg k).aestronglyMeasurable
      (hn t).aestronglyMeasurable hη hk ht'⟩
  have trunkApprox {e : ℕ} (ys : Fin e → L2 U) (η : ℝ) (hη : 0 < η) :
      ∃ T : ReLUNet n e, ∀ i, ‖ys i - toL2 U (fun z => T.eval z i)‖ < η := by
    let ν := volume.restrict U
    haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
    let f := fun (x : Fin n → ℝ) (i : Fin e) => ys i x
    have hfm : MemLp f 2 ν := MemLp.of_eval (fun i => Lp.memLp (ys i))
    have hpos : 0 < ENNReal.ofReal (η/2) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨t,ht,htm⟩ := hfm.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) hpos.ne'
    let c := fun x => (⟨t x, t.mem_range_self x⟩ : t.range)
    have hc : Measurable c := t.measurable.subtype_mk
    haveI : Nonempty (↥t.range) := ⟨c 0⟩
    obtain ⟨F,hF⟩ := finiteApprox ν id MeasurableEmbedding.id c hc Subtype.val id continuous_id
      (η/2) (by positivity)
    obtain ⟨T,hT⟩ := hF n (fun q => q.val.1) id measurable_id (fun _ _ => rfl)
    have hcont := evalCont T
    have he := splitErr ν hfm.1 htm.1 hcont.aestronglyMeasurable hη ht hT
    refine ⟨T, fun i => ?_⟩
    have hi : Continuous (fun z => T.eval z i) := (continuous_apply i).comp hcont
    obtain ⟨M,hM⟩ := hU.bddAbove_image hi.norm.continuousOn
    have hm : MemLp (fun z => T.eval z i) 2 ν := MemLp.of_bound hi.aestronglyMeasurable M
      ((ae_restrict_mem hU.measurableSet).mono fun z hz => hM ⟨z,hz,rfl⟩)
    apply (ENNReal.ofReal_lt_ofReal_iff hη).mp
    rw [ofReal_norm, toL2, dif_pos hm, ← Lp.toLp_coeFn (ys i) (Lp.memLp _),
      ← MemLp.toLp_sub, Lp.enorm_toLp]
    exact lt_of_le_of_lt (eLpNorm_mono (fun x => norm_le_pi_norm (f x - T.eval x) i)) he
  have hmem : MemLp G 2 mu := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hG2.ne
  obtain ⟨s, hs, hsmem⟩ := hmem.exists_simpleFunc_eLpNorm_sub_lt (by norm_num)
    (ENNReal.ofReal_pos.mpr (show 0 < eps / 2 by positivity)).ne'
  suffices h : ∃ (m p : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ p) (x : Fin m → Dset)
      (Apx : ReLUNet m p) (trunk : ReLUNet n (p+1)),
      eLpNorm ((s : C(Dset, ℝ) → L2 U) - deepONet U x Apx trunk) 2 mu <
        ENNReal.ofReal (eps/2) by
    obtain ⟨m,p,hm,hp,x,Apx,trunk,herr⟩ := h
    refine ⟨m,p,hm,hp,x,Apx,trunk,?_⟩
    have hN := (netCont x Apx trunk).aestronglyMeasurable (μ := mu)
    let N := deepONet U x Apx trunk
    have hid : G - N = (G - ⇑s) + (⇑s - N) := by abel
    have hb := eLpNorm_add_le (hmem.1.sub hsmem.1) (hsmem.1.sub hN) (by norm_num : 1 ≤ (2 : ENNReal))
    have htotal : eLpNorm (G - N) 2 mu < ENNReal.ofReal eps := by
      rw [hid]
      apply lt_of_le_of_lt hb
      convert ENNReal.add_lt_add hs herr using 1
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at htotal
    simpa [totalErr, N, ENNReal.rpow_two] using htotal
  let c (u : C(Dset, ℝ)) : s.range := ⟨s u, s.mem_range_self u⟩
  have hc : Measurable c := s.measurable.subtype_mk
  haveI : Nonempty (↥s.range) := ⟨c 0⟩
  let p := Fintype.card (↥s.range)
  let index : (↥s.range) ≃ Fin p := Fintype.equivFin _
  let y (i : Fin p) : L2 U := (index.symm i).val
  obtain ⟨T,hT⟩ := trunkApprox (Fin.cons (0 : L2 U) y) (eps/16) (by positivity)
  let τ (i : Fin (p+1)) := toL2 U (fun z => T.eval z i)
  let v (j : ↥s.range) (i : Fin p) : ℝ := if i = index j then 1 else 0
  let R (a : Fin p → ℝ) := τ 0 + ∑ i, a i • τ i.succ
  have hR : Continuous R := by unfold R; fun_prop
  have hval (j : ↥s.range) : R (v j) = τ 0 + τ (index j).succ := by
    simp [R,v,ite_smul]
  have h0 : ‖τ 0‖ < eps/16 := by simpa [τ] using hT 0
  have hdir (u : C(Dset, ℝ)) : ‖s u - τ (index (c u)).succ‖ < eps/16 := by
    simpa [τ,y,c] using hT (index (c u)).succ
  have hpoint (u : C(Dset, ℝ)) : ‖s u - R (v (c u))‖ ≤ eps/8 := by
    rw [hval, show s u - (τ 0 + τ (index (c u)).succ) =
      (s u - τ (index (c u)).succ) - τ 0 by abel]
    exact (norm_sub_le _ _).trans (by linarith [hdir u])
  have hmid : eLpNorm ((s : C(Dset, ℝ) → L2 U) - (fun u => R (v (c u)))) 2 mu <
      ENNReal.ofReal (eps/2/2) := by
    apply lt_of_le_of_lt (eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall hpoint))
    simp only [measure_univ, ENNReal.one_rpow, one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨F,hF⟩ := finiteApprox mu sample hsample c hc v R hR (eps/2/2) (by positivity)
  let idx := Fintype.equivFin (↥F)
  let coord (q : ↥F) := (idx q).succ
  let x : Fin (Fintype.card (↥F) + 1) → Dset :=
    Fin.cons (sensors 0) (fun j => sensors (idx.symm j).val.1)
  let enc := fun (u : C(Dset, ℝ)) j => u (x j)
  have henc : Continuous enc := continuous_pi (fun j => continuous_eval_const (x j))
  obtain ⟨A,hA⟩ := hF _ coord enc henc.measurable (by intro u q; simp [enc,coord,x,sample])
  refine ⟨_, p, by omega, Fintype.card_pos, x,A,T, ?_⟩
  have hmeas : Measurable (fun u => R (v (c u))) :=
    (measurable_of_finite (fun j => R (v j))).comp hc
  exact splitErr mu hsmem.1 hmeas.aestronglyMeasurable (netCont x A T).aestronglyMeasurable
    (by positivity) hmid hA

end DeepONetError
