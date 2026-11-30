-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.positive_threshold_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:13:31.308845+00:00
-- url     : https://prove2.me/submissions/9da2f8b5-21d1-438f-a61f-b4853eb4f697

import Theorems.hex_e2.hex_17.Thm_GirthFiltering_RandomFiltering_listGraph_api
import Theorems.hex_b5.hex_c6.Thm_GirthFiltering_RandomFiltering_edgeList_bridge
import Theorems.hex_13.hex_ea.Thm_GirthFiltering_RandomFiltering_prepare_spec
import Theorems.hex_90.hex_c6.Thm_GirthFiltering_RandomFiltering_list_cycle_witness_family
open scoped ENNReal
open MeasureTheory ProbabilityTheory GirthFiltering.RandomFiltering

namespace PTTail

lemma exp_Iic (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Set.Iic t) = ENNReal.ofReal (1 - Real.exp (-(r * t))) := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
  have := lintegral_exponentialPDF_eq_antiDeriv hr t
  rw [if_pos ht] at this
  exact this

lemma exp_Ici (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Set.Ici t) = ENNReal.ofReal (Real.exp (-(r * t))) := by
  haveI := isProbabilityMeasure_expMeasure hr
  have hsing : expMeasure r {t} = 0 := by
    have hac : expMeasure r ≪ volume := withDensity_absolutelyContinuous _ _
    exact hac (Real.volume_singleton)
  have he0 : 0 ≤ Real.exp (-(r*t)) := (Real.exp_pos _).le
  have he1 : Real.exp (-(r*t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hIoi : expMeasure r (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(r*t))) := by
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, exp_Iic r t hr ht,
      ENNReal.ofReal_sub _ he0, ENNReal.ofReal_one]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (by simpa using he1)
  apply le_antisymm
  · calc expMeasure r (Set.Ici t) ≤ expMeasure r (Set.Ioi t ∪ {t}) := by
          apply measure_mono
          intro x hx
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with h | h
          · right; exact h.symm
          · left; exact h
      _ ≤ expMeasure r (Set.Ioi t) + expMeasure r {t} := measure_union_le _ _
      _ = _ := by rw [hsing, add_zero, hIoi]
  · rw [← hIoi]; exact measure_mono Set.Ioi_subset_Ici_self

lemma law_factor_prob (G : WeightedGraph) (e : Fin G.q) :
    IsProbabilityMeasure (if 0 < G.weight e then expMeasure (G.weight e)
      else Measure.dirac (0:ℝ)) := by
  split_ifs with h
  · exact isProbabilityMeasure_expMeasure h
  · infer_instance

lemma inputLabelLaw_eq (G : WeightedGraph) : inputLabelLaw G =
    Measure.pi (fun e => if 0 < G.weight e then expMeasure (G.weight e)
      else Measure.dirac (0:ℝ)) := by
  unfold inputLabelLaw
  rfl

lemma isProb (G : WeightedGraph) : IsProbabilityMeasure (inputLabelLaw G) := by
  rw [inputLabelLaw_eq]
  haveI := law_factor_prob G
  infer_instance

lemma box_prob (G : WeightedGraph) (S : Finset (Fin G.q)) (hS : ∀ e ∈ S, 0 < G.weight e)
    (t : ℝ) (ht : 0 ≤ t) :
    inputLabelLaw G {X | ∀ e ∈ S, t ≤ X e} =
      ENNReal.ofReal (Real.exp (-(t * ∑ e ∈ S, G.weight e))) := by
  haveI := law_factor_prob G
  have hset : {X : Fin G.q → ℝ | ∀ e ∈ S, t ≤ X e} =
      Set.pi Set.univ (fun e => if e ∈ S then Set.Ici t else Set.univ) := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h e
      split_ifs with he
      · exact h e he
      · trivial
    · intro h e he
      have := h e
      rw [if_pos he] at this
      exact this
  rw [inputLabelLaw_eq, hset, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ S) (fun e _ he => by simp [he])]
  rw [Finset.prod_congr rfl (fun e he => by rw [if_pos he, if_pos (hS e he),
    exp_Ici _ _ (hS e he) ht])]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 2
  exact Finset.sum_congr rfl (fun e _ => by ring)

lemma cycle_length_le (G : WeightedGraph) (C : Cycle G) : C.length ≤ G.n := by
  simpa using Fintype.card_le_of_injective C.vertex C.vertices_distinct

instance cycle_finite (G : WeightedGraph) : Finite (Cycle G) := by
  let f : Cycle G → Σ l : Fin (G.n + 1), (Fin l.val → Fin G.n) × (Fin l.val → Fin G.q) :=
    fun C => ⟨⟨C.length, Nat.lt_succ_of_le (cycle_length_le G C)⟩, (C.vertex, C.edge)⟩
  refine Finite.of_injective f ?_
  intro C D h
  cases C
  cases D
  simp only [f, Sigma.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

lemma zeroExt_apply (G : WeightedGraph) (X : Fin G.q → ℝ) (e : Fin G.q) :
    zeroExtendedLabels G X e = if G.weight e = 0 then ⊤ else (X e : EReal) := by
  unfold zeroExtendedLabels
  rfl

lemma measurable_crit (G : WeightedGraph) :
    Measurable (fun X : Fin G.q → ℝ => criticalThreshold G (zeroExtendedLabels G X)) := by
  unfold criticalThreshold bottleneck
  refine Measurable.iSup (fun C => Measurable.iInf (fun i => ?_))
  simp only [zeroExt_apply]
  split_ifs
  · exact measurable_const
  · exact measurable_coe_real_ereal.comp (measurable_pi_apply _)

end PTTail

open PTTail

theorem solution (G : WeightedGraph) (hG : Admissible G)
    (nv : ℕ) (es : List ActiveEdge) (hp : (runCharged (prepare G)).1 = .positive nv es) :
    MeasureTheory.IsProbabilityMeasure (inputLabelLaw G) ∧
    0 < girth G ∧ girth G < ⊤ ∧
    Measurable (fun X : Fin G.q → ℝ => criticalThreshold G (zeroExtendedLabels G X)) ∧
    (∀ᵐ X ∂(inputLabelLaw G), (0 : EReal) < criticalThreshold G (zeroExtendedLabels G X) ∧
       criticalThreshold G (zeroExtendedLabels G X) < ⊤) ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal (Real.exp (-t * (girth G).toReal)) ≤
       inputLabelLaw G {X | (t : EReal) ≤ criticalThreshold G (zeroExtendedLabels G X)}) ∧
    (∀ t : ℝ, inputLabelLaw G {X | (t : EReal) ≤ criticalThreshold G (zeroExtendedLabels G X)} ≤
       ENNReal.ofReal (2 * (es.length : ℝ) * (nv : ℝ) * (2 * (es.length : ℝ) + 1) *
         Real.exp (-t * (girth G).toReal))) := by
  classical
  obtain ⟨C7, -, h7⟩ := prepare_spec
  obtain ⟨-, hf, hz, -, hpos⟩ := h7 G hG
  obtain ⟨hnv0, hes0, -, -, hwpos, hnv, hnd, hworig, hgirthL, hthr, -⟩ := hpos nv es hp
  obtain ⟨-, hbr2, -, -⟩ := edgeList_bridge G
  obtain ⟨-, api2, api3, api4, api5, -⟩ := listGraph_api
  have hnonneg : ∀ e, 0 ≤ G.weight e := hG.2.1
  have hgtop : girth G ≠ ⊤ := fun h => by
    have := hf.mpr h
    rw [hp] at this
    cases this
  have hg0 : girth G ≠ 0 := fun h => by
    have := hz.mpr h
    rw [hp] at this
    cases this
  haveI := isProb G
  have hne : Nonempty (Cycle G) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hgtop (by unfold girth; exact iInf_of_empty _)
  obtain ⟨C0, hC0⟩ :=
    exists_eq_ciInf_of_finite (f := fun C : Cycle G => ENNReal.ofReal (cycleWeight C))
  set S0 : Finset (Fin G.q) :=
    (Finset.univ.image C0.edge).filter (fun e => 0 < G.weight e) with hS0
  have hcw : cycleWeight C0 = ∑ e ∈ S0, G.weight e := by
    rw [hS0, Finset.sum_filter_of_ne
      (fun e _ he => lt_of_le_of_ne (hnonneg e) (Ne.symm he)),
      Finset.sum_image (fun i _ j _ h => C0.edges_distinct h)]
    rfl
  have hgirth_eq : girth G = ENNReal.ofReal (cycleWeight C0) := by
    rw [hC0]; rfl
  have hcw0 : 0 ≤ cycleWeight C0 := by
    rw [hcw]; exact Finset.sum_nonneg (fun e _ => hnonneg e)
  have hgR : (girth G).toReal = cycleWeight C0 := by
    rw [hgirth_eq, ENNReal.toReal_ofReal hcw0]
  have hgpos : 0 < (girth G).toReal := ENNReal.toReal_pos hg0 hgtop
  have hS0pos : ∀ e ∈ S0, 0 < G.weight e := fun e he => by
    rw [hS0, Finset.mem_filter] at he; exact he.2
  have hlow : ∀ t : ℝ, {X : Fin G.q → ℝ | ∀ e ∈ S0, t ≤ X e} ⊆
      {X | (t : EReal) ≤ criticalThreshold G (zeroExtendedLabels G X)} := by
    intro t X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    rw [hbr2]
    refine ⟨C0, fun i => ?_⟩
    rw [zeroExt_apply]
    split_ifs with h
    · exact le_top
    · refine EReal.coe_le_coe_iff.mpr (hX _ ?_)
      rw [hS0, Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        lt_of_le_of_ne (hnonneg _) (Ne.symm h)⟩
  have hae : ∀ᵐ X ∂(inputLabelLaw G), ∀ e, 0 < G.weight e → 0 < X e := by
    rw [ae_all_iff]
    intro e
    by_cases he : 0 < G.weight e
    · have hnull : inputLabelLaw G (Function.eval e ⁻¹' Set.Iic 0) = 0 := by
        rw [inputLabelLaw_eq]
        haveI := law_factor_prob G
        apply Measure.pi_eval_preimage_null
        simp only [if_pos he]
        rw [exp_Iic _ _ he le_rfl]
        simp
      rw [ae_iff]
      refine measure_mono_null (fun X hX => ?_) hnull
      simp only [Set.mem_setOf_eq, not_forall, not_lt] at hX
      obtain ⟨_, hX⟩ := hX
      exact hX
    · exact Filter.Eventually.of_forall (fun X h => absurd h he)
  have hcrit_lt_top : ∀ X : Fin G.q → ℝ, criticalThreshold G (zeroExtendedLabels G X) < ⊤ := by
    intro X
    rw [← hthr X]
    rcases api5 (es.map fun e => { e with label := readTape G X e.original }) with h | ⟨e, -, h⟩
    · rw [h]; exact bot_lt_top
    · rw [h]; exact EReal.coe_lt_top _
  refine ⟨isProb G, pos_iff_ne_zero.mpr hg0, lt_top_iff_ne_top.mpr hgtop, measurable_crit G,
    ?_, ?_, ?_⟩
  · filter_upwards [hae] with X hX
    refine ⟨?_, hcrit_lt_top X⟩
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ ∀ e ∈ S0, t ≤ X e := by
      rcases S0.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨e0, he0, hmin⟩ := S0.exists_min_image X h
        exact ⟨X e0, hX e0 (hS0pos e0 he0), hmin⟩
    have h2 : (t : EReal) ≤ criticalThreshold G (zeroExtendedLabels G X) := hlow t ht
    exact lt_of_lt_of_le (by exact_mod_cast ht0) h2
  · intro t ht
    calc ENNReal.ofReal (Real.exp (-t * (girth G).toReal))
        = inputLabelLaw G {X | ∀ e ∈ S0, t ≤ X e} := by
          rw [box_prob G S0 hS0pos t ht, hgR, hcw, neg_mul]
      _ ≤ _ := measure_mono (hlow t)
  · intro t
    have hm1 : (1:ℝ) ≤ es.length := by exact_mod_cast List.length_pos_of_ne_nil hes0
    have hn1 : (1:ℝ) ≤ nv := by exact_mod_cast hnv0
    rcases lt_or_ge t 0 with ht | ht
    · calc inputLabelLaw G _ ≤ 1 := prob_le_one
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 ≤ Real.exp (-t * (girth G).toReal) := Real.one_le_exp (by nlinarith)
          have h2 : 1 ≤ 2 * (es.length:ℝ) * nv * (2 * es.length + 1) := by
            have : (1:ℝ) ≤ (es.length:ℝ) * nv := by nlinarith
            nlinarith
          nlinarith
    · have hgL : ∀ C : ListCycle es, (girth G).toReal ≤ listWeight (cycleEdges C) := by
        intro C
        have h := hgirthL C
        have hpos : 0 < ENNReal.ofReal (listWeight (cycleEdges C)) :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr hg0) h
        exact ENNReal.toReal_le_of_le_ofReal (ENNReal.ofReal_pos.mp hpos).le h
      obtain ⟨K, hKcard, hKw, hKhit⟩ := list_cycle_witness_family es hwpos _ hgpos hgL
      let o : Fin es.length → Fin G.q := fun i =>
        ⟨(es.get i).original, (hworig _ (List.get_mem es i)).fst⟩
      have ho_w : ∀ i, G.weight (o i) = (es.get i).weight := fun i =>
        ((hworig _ (List.get_mem es i)).snd).symm
      have ho_inj : Function.Injective o := by
        intro i j hij
        have h1 : (es.get i).original = (es.get j).original := congrArg Fin.val hij
        have hinj := List.nodup_iff_injective_get.mp hnd
        apply Fin.ext
        have h2 := @hinj ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ (by simpa using h1)
        simpa using congrArg Fin.val h2
      let B : Finset (Fin es.length) → Set (Fin G.q → ℝ) :=
        fun S => {X | ∀ e ∈ S.image o, t ≤ X e}
      have hsub : {X | (t:EReal) ≤ criticalThreshold G (zeroExtendedLabels G X)} ⊆
          ⋃ S ∈ K, B S := by
        intro X hX
        simp only [Set.mem_setOf_eq] at hX
        rw [← hthr X] at hX
        set LX := es.map (fun e => { e with label := readTape G X e.original }) with hLX
        obtain ⟨C⟩ := (api4 LX t).mp hX
        obtain ⟨C', hC'⟩ := api3 _ LX id (fun e => ⟨rfl, rfl⟩)
          (by rw [List.map_id]; exact List.filter_sublist.subperm) C
        have hlab : ∀ j, t ≤ (LX.get (C'.edge j)).label := by
          intro j
          have hmem : LX.get (C'.edge j) ∈ cycleEdges C' := List.mem_ofFn.mpr ⟨j, rfl⟩
          rw [hC', List.map_id] at hmem
          have := (api2 _ C).subset hmem
          rw [List.mem_filter] at this
          simpa using this.2
        have hlen : LX.length = es.length := by simp [hLX]
        let C'' : ListCycle es :=
          { length := C'.length, positive := C'.positive, vertex := C'.vertex,
            edge := fun j => Fin.cast hlen (C'.edge j),
            vertices_distinct := C'.vertices_distinct,
            edges_distinct := fun a b h => C'.edges_distinct (Fin.cast_injective hlen h),
            incident := fun i => by
              have h := C'.incident i
              simpa [hLX, ActiveEdge.Joins] using h }
        obtain ⟨S, hSK, hS⟩ := hKhit C''
        simp only [Set.mem_iUnion]
        refine ⟨S, hSK, ?_⟩
        intro e he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨j, hj⟩ := hS i hi
        have h3 := hlab j
        have hij : (C'.edge j).val = i.val := by rw [← hj]; rfl
        have h4 : (LX.get (C'.edge j)).label = X (o i) := by
          have hlt : (es.get i).original < G.q := (hworig _ (List.get_mem es i)).fst
          simp only [hLX, List.get_eq_getElem, List.getElem_map, hij, readTape]
          rw [dif_pos (by simpa using hlt)]
          rfl
        rw [h4] at h3
        exact h3
      have hB : ∀ S ∈ K, inputLabelLaw G (B S) ≤
          ENNReal.ofReal (Real.exp (-t * (girth G).toReal)) := by
        intro S hS
        have hpS : ∀ e ∈ S.image o, 0 < G.weight e := by
          intro e he
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
          rw [ho_w]; exact hwpos _ (List.get_mem es i)
        rw [show inputLabelLaw G (B S) = _ from box_prob G (S.image o) hpS t ht]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_image (fun i _ j _ h => ho_inj h)]
        have : (girth G).toReal ≤ ∑ i ∈ S, G.weight (o i) := by
          simp only [ho_w]
          simpa using hKw S hS
        nlinarith
      calc inputLabelLaw G _ ≤ inputLabelLaw G (⋃ S ∈ K, B S) := measure_mono hsub
        _ ≤ ∑ S ∈ K, inputLabelLaw G (B S) := measure_biUnion_finset_le K B
        _ ≤ ∑ S ∈ K, ENNReal.ofReal (Real.exp (-t * (girth G).toReal)) :=
            Finset.sum_le_sum hB
        _ = ENNReal.ofReal (K.card * Real.exp (-t * (girth G).toReal)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast]
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [hnv]
            exact mul_le_mul_of_nonneg_right hKcard (Real.exp_pos _).le
