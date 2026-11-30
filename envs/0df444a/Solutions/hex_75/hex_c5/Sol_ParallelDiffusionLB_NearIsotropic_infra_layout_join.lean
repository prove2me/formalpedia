-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.infra_layout_join
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:59:22.627797+00:00
-- url     : https://prove2.me/submissions/787aa690-d086-4094-839e-f59b475d45d9

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic
noncomputable section
namespace F1

lemma uf_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] (S : Finset α) (y : α) :
    uniformFinset S {y} = (S.card : ℝ≥0∞)⁻¹ * (if y ∈ S then 1 else 0) := by
  classical
  simp only [uniformFinset, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_congr rfl (fun y' _ => Measure.dirac_apply' y' (measurableSet_singleton y))]
  simp [Set.indicator_apply, eq_comm]

lemma uf_univ {α : Type*} [MeasurableSpace α] (S : Finset α) :
    uniformFinset S Set.univ = (S.card : ℝ≥0∞)⁻¹ * S.card := by
  simp [uniformFinset, Measure.smul_apply]

instance uf_finite {α : Type*} [MeasurableSpace α] (S : Finset α) : IsFiniteMeasure (uniformFinset S) := by
  constructor
  rw [uf_univ]
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by exact_mod_cast h)) (ENNReal.natCast_lt_top _)

lemma uf_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
    (S : Finset α) (f : α → β) (hf : Function.Injective f) (hfm : Measurable f) :
    (uniformFinset S).map f = uniformFinset (S.image f) := by
  classical
  simp only [uniformFinset]
  rw [Measure.map_smul, Finset.card_image_of_injective _ hf]
  congr 1
  rw [Measure.map_finset_sum hfm.aemeasurable, Finset.sum_image (fun a _ b _ h => hf h)]
  exact Finset.sum_congr rfl (fun y _ => Measure.map_dirac' hfm y)

lemma uf_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (S : (i : ι) → Finset (α i)) :
    Measure.pi (fun i => uniformFinset (S i)) = uniformFinset (Fintype.piFinset S) := by
  classical
  apply Measure.ext_of_singleton
  intro θ
  rw [Measure.pi_singleton, uf_singleton, Fintype.card_piFinset]
  simp_rw [uf_singleton]
  by_cases h : θ ∈ Fintype.piFinset S
  · rw [if_pos h]
    rw [Fintype.mem_piFinset] at h
    simp only [h, if_true, mul_one]
    push_cast
    rw [ENNReal.prod_inv_distrib]
    intro i _ j _ _; left; simp only [ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero]
    exact Finset.ne_empty_of_mem (h i)
  · rw [if_neg h, mul_zero]
    rw [Fintype.mem_piFinset] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma uf_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [Countable α] [Countable β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) :
    (uniformFinset A).prod (uniformFinset B) = uniformFinset (A ×ˢ B) := by
  classical
  apply Measure.ext_of_singleton
  intro p
  rw [← Set.singleton_prod_singleton (a := p.1) (b := p.2), Measure.prod_prod, uf_singleton, uf_singleton,
    Set.singleton_prod_singleton, uf_singleton, Finset.card_product]
  simp only [Finset.mem_product, Prod.mk.eta]
  by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ B <;> simp [h1, h2]
  rw [ENNReal.mul_inv] <;> simp

open Layout

lemma coord_val (L : Layout) (j : Fin L.B) (i : Fin L.m) : (L.coord j i).val = j.val * L.m + i.val := rfl
lemma padCoord_val (L : Layout) (i : Fin L.pad) : (L.padCoord i).val = L.B * L.m + i.val := rfl

lemma coord_inj (L : Layout) {j j' : Fin L.B} {i i' : Fin L.m} (h : L.coord j i = L.coord j' i') :
    j = j' ∧ i = i' := by
  have h1 := congrArg Fin.val h
  rw [coord_val, coord_val] at h1
  have hm := L.m_pos
  have hi := i.isLt; have hi' := i'.isLt
  have hdiv1 : (j.val * L.m + i.val) / L.m = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi, zero_add]
  have hdiv2 : (j'.val * L.m + i'.val) / L.m = j'.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi', zero_add]
  have hjj : j.val = j'.val := by rw [← hdiv1, ← hdiv2, h1]
  refine ⟨Fin.ext hjj, Fin.ext ?_⟩
  rw [hjj] at h1; omega

lemma coord_ne_pad (L : Layout) (j : Fin L.B) (i : Fin L.m) (k : Fin L.pad) : L.coord j i ≠ L.padCoord k := by
  intro h
  have h1 := congrArg Fin.val h
  rw [coord_val, padCoord_val] at h1
  have hj := j.isLt; have hi := i.isLt
  have : j.val * L.m + i.val < L.B * L.m := by
    calc j.val * L.m + i.val < j.val * L.m + L.m := by omega
      _ = (j.val + 1) * L.m := by ring
      _ ≤ L.B * L.m := Nat.mul_le_mul_right _ hj
  omega

lemma padCoord_inj (L : Layout) {k k' : Fin L.pad} (h : L.padCoord k = L.padCoord k') : k = k' := by
  have h1 := congrArg Fin.val h
  rw [padCoord_val, padCoord_val] at h1
  exact Fin.ext (by omega)

lemma cover (L : Layout) (k : Fin L.d) : (∃ j i, L.coord j i = k) ∨ (∃ i, L.padCoord i = k) := by
  have hk := k.isLt
  by_cases h : k.val < L.B * L.m
  · left
    have hm := L.m_pos
    refine ⟨⟨k.val / L.m, ?_⟩, ⟨k.val % L.m, Nat.mod_lt _ hm⟩, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul hm).2 h
    · apply Fin.ext; rw [coord_val]; simp only; exact Nat.div_add_mod' k.val L.m
  · right
    refine ⟨⟨k.val - L.B * L.m, ?_⟩, ?_⟩
    · have : k.val < L.B * L.m + L.pad := hk
      omega
    · apply Fin.ext; rw [padCoord_val]; simp only; omega

lemma join_apply (L : Layout) (x : Fin L.B → E L.m) (z : E L.pad) (k : Fin L.d) :
    L.join x z k = (∑ j, ∑ i, if k = L.coord j i then x j i else 0) +
      ∑ i, if k = L.padCoord i then z i else 0 := by
  classical
  simp only [Layout.join, PiLp.add_apply]
  rw [WithLp.ofLp_sum]
  simp [Pi.single_apply]

lemma join_coord (L : Layout) (x : Fin L.B → E L.m) (z : E L.pad) (j : Fin L.B) (i : Fin L.m) :
    L.join x z (L.coord j i) = x j i := by
  classical
  rw [join_apply]
  have h2 : (∑ i', if L.coord j i = L.padCoord i' then z i' else (0:ℝ)) = 0 :=
    Finset.sum_eq_zero (fun i' _ => if_neg (coord_ne_pad L j i i'))
  rw [h2, add_zero, Finset.sum_eq_single j, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; exact hb (coord_inj L h).2.symm
  · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro c _; rw [if_neg]; intro h; exact hb (coord_inj L h).1.symm
  · simp

lemma join_pad (L : Layout) (x : Fin L.B → E L.m) (z : E L.pad) (i : Fin L.pad) :
    L.join x z (L.padCoord i) = z i := by
  classical
  rw [join_apply]
  have h1 : (∑ j, ∑ i', if L.padCoord i = L.coord j i' then x j i' else (0:ℝ)) = 0 :=
    Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun i' _ => if_neg (fun h => coord_ne_pad L j i' i h.symm)))
  rw [h1, zero_add, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; exact hb (padCoord_inj L h).symm
  · simp

lemma ext_layout (L : Layout) {u v : E L.d} (h1 : ∀ j i, u (L.coord j i) = v (L.coord j i))
    (h2 : ∀ i, u (L.padCoord i) = v (L.padCoord i)) : u = v := by
  ext k
  rcases cover L k with ⟨j, i, rfl⟩ | ⟨i, rfl⟩
  · exact h1 j i
  · exact h2 i

def eqv (L : Layout) : (Fin L.B × Fin L.m) ⊕ Fin L.pad ≃ Fin L.d :=
  Equiv.ofBijective (fun s => Sum.elim (fun p => L.coord p.1 p.2) L.padCoord s) (by
    constructor
    · rintro (⟨j, i⟩ | i) (⟨j', i'⟩ | i') h
      · simp only [Sum.elim_inl] at h
        obtain ⟨h1, h2⟩ := coord_inj L h; subst h1; subst h2; rfl
      · exact absurd h (coord_ne_pad L _ _ _)
      · exact absurd h.symm (coord_ne_pad L _ _ _)
      · simp only [Sum.elim_inr] at h; rw [padCoord_inj L h]
    · intro k
      rcases cover L k with ⟨j, i, h⟩ | ⟨i, h⟩
      · exact ⟨Sum.inl (j, i), h⟩
      · exact ⟨Sum.inr i, h⟩)

lemma sum_layout (L : Layout) (f : Fin L.d → ℝ) :
    ∑ k, f k = (∑ j, ∑ i, f (L.coord j i)) + ∑ i, f (L.padCoord i) := by
  rw [← (eqv L).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem layout_join (L : Layout) :
    (∀ (x : Fin L.B → E L.m) (z : E L.pad) (j : Fin L.B), L.block (L.join x z) j = x j) ∧
    (∀ (x : Fin L.B → E L.m) (z : E L.pad), L.padding (L.join x z) = z) ∧
    (∀ x : E L.d, L.join (L.block x) (L.padding x) = x) ∧
    (∀ (x : Fin L.B → E L.m) (z : E L.pad), ‖L.join x z‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 + ‖z‖ ^ 2) ∧
    (∀ (x x' : Fin L.B → E L.m) (z z' : E L.pad), L.join x z + L.join x' z' = L.join (x + x') (z + z')) ∧
    (∀ (c : ℝ) (x : Fin L.B → E L.m) (z : E L.pad), c • L.join x z = L.join (c • x) (c • z)) ∧
    Continuous (fun p : (Fin L.B → E L.m) × E L.pad => L.join p.1 p.2) ∧
    (∀ j, Continuous (fun x : E L.d => L.block x j)) ∧ Continuous (fun x : E L.d => L.padding x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x z j; ext i; simp [Layout.block, join_coord]
  · intro x z; ext i; simp [Layout.padding, join_pad]
  · intro x; apply ext_layout L
    · intro j i; rw [join_coord]; simp [Layout.block]
    · intro i; rw [join_pad]; simp [Layout.padding]
  · intro x z
    rw [EuclideanSpace.real_norm_sq_eq, sum_layout]
    simp only [join_coord, join_pad, EuclideanSpace.real_norm_sq_eq]
  · intro x x' z z'; apply ext_layout L
    · intro j i; simp [join_coord]
    · intro i; simp [join_pad]
  · intro c x z; apply ext_layout L
    · intro j i; simp [join_coord]
    · intro i; simp [join_pad]
  · have : (fun p : (Fin L.B → E L.m) × E L.pad => L.join p.1 p.2) =
        fun p => WithLp.toLp 2 (fun k => L.join p.1 p.2 k) := rfl
    rw [this]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    simp_rw [join_apply]
    refine Continuous.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_)
      (continuous_finsetSum _ fun i _ => ?_)
    · split_ifs
      · fun_prop
      · exact continuous_const
    · split_ifs
      · fun_prop
      · exact continuous_const
  · intro j; unfold Layout.block; fun_prop
  · unfold Layout.padding; fun_prop


lemma vertex_injective (m : ℕ) : Function.Injective (vertex (m := m)) := by
  intro y y' h
  funext i
  have := congrArg (fun v : E m => v i) h
  simp only [vertex] at this
  cases hy : y i <;> cases hy' : y' i <;> simp_all <;> norm_num at this

lemma center_injective (L : Layout) :
    Function.Injective (fun yz : (Fin L.B → Cube L.m) × Cube L.pad =>
      L.join (fun j => vertex (yz.1 j)) (vertex yz.2)) := by
  intro a b h
  have hl := layout_join L
  simp only at h
  have h1 : ∀ j, vertex (a.1 j) = vertex (b.1 j) := by
    intro j; have := congrArg (fun x => L.block x j) h; simpa only [hl.1] using this
  have h2 : vertex a.2 = vertex b.2 := by
    have := congrArg (fun x => L.padding x) h; simpa only [hl.2.1] using this
  exact Prod.ext (funext fun j => vertex_injective _ (h1 j)) (vertex_injective _ h2)

theorem uniform_laws (L : Layout) (S : L.Books) (n : Fin L.B → ℕ) (m : ℕ) (T : Finset (Cube m)) :
    codePrior T = uniformFinset (T.image vertex) ∧
    cubePrior m = uniformFinset ((Finset.univ : Finset (Cube m)).image vertex) ∧
    L.centerLaw S = uniformFinset ((Fintype.piFinset S ×ˢ (Finset.univ : Finset (Cube L.pad))).image
      (fun yz => L.join (fun j => vertex (yz.1 j)) (vertex yz.2))) ∧
    L.instanceLaw n = uniformFinset (Fintype.piFinset fun j =>
      (Finset.univ : Finset (Cube L.m)).powersetCard (n j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact uf_map _ _ (vertex_injective m) (measurable_of_countable _)
  · exact uf_map _ _ (vertex_injective m) (measurable_of_countable _)
  · unfold Layout.centerLaw
    rw [uf_pi, uf_prod]
    exact uf_map _ _ (center_injective L) (measurable_of_countable _)
  · unfold Layout.instanceLaw codebookLaw
    exact uf_pi _


lemma inner_join (L : Layout) (x : Fin L.B → E L.m) (z : E L.pad) (t : E L.d) :
    ⟪L.join x z, t⟫ = ∑ j, ⟪x j, L.block t j⟫ + ⟪z, L.padding t⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_layout]
  simp [join_coord, join_pad, Layout.block, Layout.padding]

lemma charFun_join (L : Layout) {α : Fin L.B → Type*} {β : Type*} [∀ j, MeasurableSpace (α j)]
    [MeasurableSpace β] (μ : (j : Fin L.B) → Measure (α j)) [∀ j, IsFiniteMeasure (μ j)]
    (ν : Measure β) [IsFiniteMeasure ν] (f : (j : Fin L.B) → α j → E L.m) (hf : ∀ j, Measurable (f j))
    (h : β → E L.pad) (hh : Measurable h) (t : E L.d) :
    charFun (((Measure.pi μ).prod ν).map (fun p => L.join (fun j => f j (p.1 j)) (h p.2))) t =
      (∏ j, charFun ((μ j).map (f j)) (L.block t j)) * charFun (ν.map h) (L.padding t) := by
  have hjc := (layout_join L).2.2.2.2.2.2.1
  have hmeas : Measurable (fun p : ((j : Fin L.B) → α j) × β => L.join (fun j => f j (p.1 j)) (h p.2)) := by
    have : (fun p : ((j : Fin L.B) → α j) × β => L.join (fun j => f j (p.1 j)) (h p.2)) =
      (fun q : (Fin L.B → E L.m) × E L.pad => L.join q.1 q.2) ∘
        (fun p => ((fun j => f j (p.1 j)), h p.2)) := rfl
    rw [this]
    exact hjc.measurable.comp ((measurable_pi_lambda _ fun j => (hf j).comp ((measurable_pi_apply j).comp measurable_fst)).prodMk (hh.comp measurable_snd))
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  simp_rw [inner_join, ofReal_add, ofReal_sum, add_mul, Finset.sum_mul, Complex.exp_add, Complex.exp_sum]
  rw [integral_prod_mul (f := fun y : (j : Fin L.B) → α j => ∏ j, cexp (↑⟪f j (y j), L.block t j⟫ * I))
    (g := fun z : β => cexp (↑⟪h z, L.padding t⟫ * I))]
  rw [integral_fintype_prod_eq_prod (f := fun j (y : α j) => cexp (↑⟪f j y, L.block t j⟫ * I))]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [charFun_apply, integral_map (hf j).aemeasurable (by fun_prop)]
  · rw [charFun_apply, integral_map hh.aemeasurable (by fun_prop)]

lemma charFun_smoothLaw {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ] (τ : ℝ) (t : E d) :
    charFun (smoothLaw μ τ) t = charFun μ t * cexp (-((‖τ • t‖ : ℝ) : ℂ) ^ 2 / 2) := by
  rw [smoothLaw, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_add_left, ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (f := fun y : E d => cexp (↑⟪y, t⟫ * I)) (g := fun z : E d => cexp (↑⟪τ • z, t⟫ * I))]
  congr 1
  have := charFun_stdGaussian (E := E d) (τ • t)
  rw [charFun_apply] at this
  rw [← this]
  congr 1; funext z; congr 3
  rw [real_inner_smul_left, real_inner_smul_right]

end F1

namespace F1
open Layout

lemma gauss_factor (L : Layout) (τ : ℝ) (t : E L.d) :
    cexp (-((‖τ • t‖ : ℝ) : ℂ) ^ 2 / 2) =
      (∏ j, cexp (-((‖τ • L.block t j‖ : ℝ) : ℂ) ^ 2 / 2)) * cexp (-((‖τ • L.padding t‖ : ℝ) : ℂ) ^ 2 / 2) := by
  have hn := (layout_join L).2.2.2.1 (L.block t) (L.padding t)
  rw [(layout_join L).2.2.1 t] at hn
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hn' : ((‖t‖ : ℝ) : ℂ) ^ 2 = ∑ j, ((‖L.block t j‖ : ℝ) : ℂ) ^ 2 + ((‖L.padding t‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hn
  simp only [norm_smul, Complex.ofReal_mul, mul_pow]
  rw [hn', ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem targetLaw_product (L : Layout) (S : L.Books) (τ : ℝ) :
    L.targetLaw S τ = ((Measure.pi fun j => blockLaw (S j) τ).prod (nullLaw L.pad τ)).map
      (fun p => L.join p.1 p.2) := by
  have hjc := (layout_join L).2.2.2.2.2.2.1
  haveI : IsFiniteMeasure (L.centerLaw S) := by unfold Layout.centerLaw; infer_instance
  haveI : ∀ j, IsFiniteMeasure (blockLaw (S j) τ) := fun j => by
    unfold blockLaw smoothLaw codePrior; infer_instance
  haveI : IsFiniteMeasure (nullLaw L.pad τ) := by unfold nullLaw smoothLaw cubePrior; infer_instance
  haveI : IsFiniteMeasure (((Measure.pi fun j => blockLaw (S j) τ).prod (nullLaw L.pad τ)).map
      (fun p => L.join p.1 p.2)) := inferInstance
  haveI : IsFiniteMeasure (L.targetLaw S τ) := by unfold Layout.targetLaw smoothLaw; infer_instance
  apply Measure.ext_of_charFun
  funext t
  have h2 := charFun_join L (fun j => blockLaw (S j) τ) (nullLaw L.pad τ) (fun _ => id)
    (fun _ => measurable_id) id measurable_id t
  simp only [Measure.map_id, id] at h2
  rw [h2, Layout.targetLaw, charFun_smoothLaw]
  have h1 := charFun_join L (fun j => uniformFinset (S j)) (uniformFinset (Finset.univ : Finset (Cube L.pad)))
    (fun _ => vertex) (fun _ => measurable_of_countable _) vertex (measurable_of_countable _) t
  unfold Layout.centerLaw
  rw [h1]
  simp only [blockLaw, nullLaw, charFun_smoothLaw, codePrior, cubePrior]
  rw [gauss_factor L τ t, Finset.prod_mul_distrib]
  ring

end F1

namespace F1
open Layout

lemma integral_uf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (T : Finset α) (f : α → ℝ) :
    ∫ y, f y ∂(uniformFinset T) = (T.card : ℝ)⁻¹ * ∑ y ∈ T, f y := by
  rw [uniformFinset, integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv]
  · intro y _; exact integrable_dirac (by simp) |>.mono_measure le_rfl

lemma sd_map {m : ℕ} {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (T : Finset α) (f : α → E m) (τ : ℝ) (z : E m) :
    smoothDensity ((uniformFinset T).map f) τ z = (T.card : ℝ)⁻¹ * ∑ y ∈ T, gaussianDensity m τ (z - f y) := by
  rw [smoothDensity, integral_map (measurable_of_countable _).aemeasurable
    (Measurable.aestronglyMeasurable (by unfold gaussianDensity; fun_prop)), integral_uf]

lemma join_sub (L : Layout) (x : E L.d) (a : Fin L.B → E L.m) (b : E L.pad) :
    x - L.join a b = L.join (fun j => L.block x j - a j) (L.padding x - b) := by
  have hl := layout_join L
  conv_lhs => rw [← hl.2.2.1 x]
  have : L.join a b = L.join ((-1:ℝ) • (-1:ℝ) • a) ((-1:ℝ) • (-1:ℝ) • b) := by simp
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (L.join a b), hl.2.2.2.2.2.1, hl.2.2.2.2.1]
  congr 1
  · funext j; simp [sub_eq_add_neg]
  · simp [sub_eq_add_neg]

lemma gd_join (L : Layout) (τ : ℝ) (hτ : 0 < τ) (u : Fin L.B → E L.m) (w : E L.pad) :
    gaussianDensity L.d τ (L.join u w) =
      (∏ j, gaussianDensity L.m τ (u j)) * gaussianDensity L.pad τ w := by
  have hn := (layout_join L).2.2.2.1 u w
  have hc : 0 < Real.sqrt (2 * Real.pi) * τ := by positivity
  simp only [gaussianDensity]
  rw [hn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum]
  have : -(∑ j, ‖u j‖ ^ 2 + ‖w‖ ^ 2) / (2 * τ ^ 2) = (∑ j, -‖u j‖ ^ 2 / (2 * τ ^ 2)) + -‖w‖ ^ 2 / (2 * τ ^ 2) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]; ring
  rw [this, Real.exp_add]
  have key : (Real.sqrt (2 * Real.pi) * τ) ^ (-(L.d : ℤ)) =
      ((Real.sqrt (2 * Real.pi) * τ) ^ (-(L.m : ℤ))) ^ L.B * (Real.sqrt (2 * Real.pi) * τ) ^ (-(L.pad : ℤ)) := by
    rw [← zpow_natCast ((Real.sqrt (2 * Real.pi) * τ) ^ (-(L.m : ℤ))) L.B, ← zpow_mul, ← zpow_add₀ hc.ne']
    congr 1; simp [Layout.d]; ring
  rw [key]
  ring

lemma sd_center (L : Layout) (S : L.Books) (τ : ℝ) (hτ : 0 < τ) (x : E L.d) :
    smoothDensity (L.centerLaw S) τ x =
      (∏ j, smoothDensity (codePrior (S j)) τ (L.block x j)) * smoothDensity (cubePrior L.pad) τ (L.padding x) := by
  have hjc := (layout_join L).2.2.2.2.2.2.1
  have hmeas : Measurable (fun yz : (Fin L.B → Cube L.m) × Cube L.pad => L.join (fun j => vertex (yz.1 j)) (vertex yz.2)) :=
    measurable_of_countable _
  rw [smoothDensity, Layout.centerLaw, integral_map hmeas.aemeasurable
    (Measurable.aestronglyMeasurable (by unfold gaussianDensity; fun_prop))]
  simp_rw [join_sub, gd_join L τ hτ]
  rw [integral_prod_mul (f := fun y : Fin L.B → Cube L.m => ∏ j, gaussianDensity L.m τ (L.block x j - vertex (y j)))
    (g := fun z : Cube L.pad => gaussianDensity L.pad τ (L.padding x - vertex z))]
  rw [integral_fintype_prod_eq_prod (f := fun j (y : Cube L.m) => gaussianDensity L.m τ (L.block x j - vertex y))]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [codePrior, smoothDensity, integral_map (measurable_of_countable _).aemeasurable
      (Measurable.aestronglyMeasurable (by unfold gaussianDensity; fun_prop))]
  · rw [cubePrior, smoothDensity, integral_map (measurable_of_countable _).aemeasurable
      (Measurable.aestronglyMeasurable (by unfold gaussianDensity; fun_prop))]

end F1

namespace F1
open Layout InnerProductSpace

def blockCLM (L : Layout) (j : Fin L.B) : E L.d →L[ℝ] E L.m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => L.block x j
      map_add' := fun x y => by ext i; simp [Layout.block]
      map_smul' := fun c x => by ext i; simp [Layout.block] }

def padCLM (L : Layout) : E L.d →L[ℝ] E L.pad :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => L.padding x
      map_add' := fun x y => by ext i; simp [Layout.padding]
      map_smul' := fun c x => by ext i; simp [Layout.padding] }

lemma gd_pos {m : ℕ} (τ : ℝ) (hτ : 0 < τ) (w : E m) : 0 < gaussianDensity m τ w := by
  unfold gaussianDensity; positivity

lemma sd_pos {m : ℕ} (T : Finset (Cube m)) (hT : T.Nonempty) (τ : ℝ) (hτ : 0 < τ) (z : E m) :
    0 < smoothDensity ((uniformFinset T).map vertex) τ z := by
  rw [sd_map]
  have : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
  exact mul_pos (inv_pos.2 this) (Finset.sum_pos (fun y _ => gd_pos τ hτ _) hT)

lemma sd_diff {m : ℕ} (T : Finset (Cube m)) (τ : ℝ) (z : E m) :
    DifferentiableAt ℝ (fun z => smoothDensity ((uniformFinset T).map vertex) τ z) z := by
  simp_rw [sd_map]
  unfold gaussianDensity
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun y _ => DifferentiableAt.const_mul ?_ _) _
  have hn : DifferentiableAt ℝ (fun w : E m => ‖w - vertex y‖ ^ 2) z :=
    (differentiableAt_id.sub_const (vertex y)).norm_sq ℝ
  fun_prop

lemma logsd_hasGrad {m : ℕ} (T : Finset (Cube m)) (hT : T.Nonempty) (τ : ℝ) (hτ : 0 < τ) (z : E m) :
    HasFDerivAt (fun z => Real.log (smoothDensity ((uniformFinset T).map vertex) τ z))
      (fderiv ℝ (fun z => Real.log (smoothDensity ((uniformFinset T).map vertex) τ z)) z) z :=
  ((sd_diff T τ z).log (sd_pos T hT τ hτ z).ne').hasFDerivAt

theorem score_centerLaw (L : Layout) (S : L.Books) (hS : L.booksValid S) (τ : ℝ) (hτ : 0 < τ)
    (x : E L.d) :
    score (L.centerLaw S) τ x =
      L.join (fun j => blockScore (S j) τ (L.block x j)) (nullScore L.pad τ (L.padding x)) := by
  have hfun : (fun x => Real.log (smoothDensity (L.centerLaw S) τ x)) =
      fun x => (∑ j, Real.log (smoothDensity (codePrior (S j)) τ (blockCLM L j x))) +
        Real.log (smoothDensity (cubePrior L.pad) τ (padCLM L x)) := by
    funext x
    rw [sd_center L S τ hτ x, Real.log_mul, Real.log_prod]
    · rfl
    · intro j _; exact (sd_pos (S j) (hS j) τ hτ _).ne'
    · exact Finset.prod_ne_zero_iff.2 (fun j _ => (sd_pos (S j) (hS j) τ hτ _).ne')
    · exact (sd_pos _ Finset.univ_nonempty τ hτ _).ne'
  have hD : HasFDerivAt (fun x => (∑ j, Real.log (smoothDensity (codePrior (S j)) τ (blockCLM L j x))) +
        Real.log (smoothDensity (cubePrior L.pad) τ (padCLM L x)))
      ((∑ j, (fderiv ℝ (fun z => Real.log (smoothDensity (codePrior (S j)) τ z)) (blockCLM L j x)).comp
          (blockCLM L j)) +
        (fderiv ℝ (fun z => Real.log (smoothDensity (cubePrior L.pad) τ z)) (padCLM L x)).comp (padCLM L)) x := by
    apply HasFDerivAt.add
    · apply HasFDerivAt.fun_sum
      intro j _
      exact (logsd_hasGrad (S j) (hS j) τ hτ _).comp x (blockCLM L j).hasFDerivAt
    · exact (logsd_hasGrad _ Finset.univ_nonempty τ hτ _).comp x (padCLM L).hasFDerivAt
  have hG : HasGradientAt (fun x => Real.log (smoothDensity (L.centerLaw S) τ x))
      (L.join (fun j => blockScore (S j) τ (L.block x j)) (nullScore L.pad τ (L.padding x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hfun]
    refine hD.congr_fderiv ?_
    ext h
    simp only [toDual_apply_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum',
      Finset.sum_apply, ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [inner_join]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [blockScore, score, gradient, toDual_symm_apply]
      rfl
    · simp only [nullScore, score, gradient, toDual_symm_apply]
      rfl
  exact hG.gradient

end F1


open ParallelDiffusionLB.NearIsotropic

theorem solution (L : Layout) :
    (∀ (x : Fin L.B → E L.m) (z : E L.pad) (j : Fin L.B), L.block (L.join x z) j = x j) ∧
    (∀ (x : Fin L.B → E L.m) (z : E L.pad), L.padding (L.join x z) = z) ∧
    (∀ x : E L.d, L.join (L.block x) (L.padding x) = x) ∧
    (∀ (x : Fin L.B → E L.m) (z : E L.pad), ‖L.join x z‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 + ‖z‖ ^ 2) ∧
    (∀ (x x' : Fin L.B → E L.m) (z z' : E L.pad), L.join x z + L.join x' z' = L.join (x + x') (z + z')) ∧
    (∀ (c : ℝ) (x : Fin L.B → E L.m) (z : E L.pad), c • L.join x z = L.join (c • x) (c • z)) ∧
    Continuous (fun p : (Fin L.B → E L.m) × E L.pad => L.join p.1 p.2) ∧
    (∀ j, Continuous (fun x : E L.d => L.block x j)) ∧ Continuous (fun x : E L.d => L.padding x) := by
  exact F1.layout_join ..
