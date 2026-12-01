-- Prove2me | solution 1 for CPDNetworks.Unknown.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:29:04.09759+00:00
-- url     : https://prove2.me/submissions/2dc945d8-ea9c-48d5-9502-17baafa6ff5e

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_17.hex_1d.Def_CPDNetworks_Unknown_Setting
import Theorems.hex_89.hex_5b.Thm_CPDNetworks_Unknown_proposition_11

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

/-- Bernoulli measure on `Bool` with success probability `b`. -/
noncomputable def bm (b : ℝ) : Measure Bool :=
  ENNReal.ofReal b • Measure.dirac true + ENNReal.ofReal (1 - b) • Measure.dirac false

lemma bm_apply (b : ℝ) (S : Set Bool) :
    bm b S = ENNReal.ofReal b * S.indicator 1 true + ENNReal.ofReal (1 - b) * S.indicator 1 false := by
  simp [bm, Measure.dirac_apply']

lemma bm_singleton (b : ℝ) (x : Bool) : bm b {x} = ENNReal.ofReal (bern b x) := by
  cases x <;> simp [bm, bern, Measure.dirac_apply']

instance bm_prob (b : ℝ) [Fact (0 ≤ b ∧ b ≤ 1)] : IsProbabilityMeasure (bm b) := by
  have h := (Fact.out : 0 ≤ b ∧ b ≤ 1)
  constructor
  simp only [bm, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h.1 (by linarith)]
  simp

lemma bm_isProb (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : IsProbabilityMeasure (bm b) := by
  have : Fact (0 ≤ b ∧ b ≤ 1) := ⟨⟨h0, h1⟩⟩
  infer_instance

lemma integral_bm (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) (f : Bool → ℝ) :
    ∫ x, f x ∂(bm b) = b * f true + (1 - b) * f false := by
  rw [bm, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  · simp [smul_eq_mul]
  · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
  · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top

/-- Index set of Prop. 11: pairs `i ≤ j`. -/
abbrev Idx (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- The block of Bernoulli coordinates of one pair: one bit per time. -/
abbrev Blk (T : ℕ) := Fin T → Bool

/-- The sample space: one block per index `i ≤ j` (diagonal blocks are dummies). -/
abbrev Om (n T : ℕ) := Idx n → Blk T

/-- Law of the block of index `i`. -/
noncomputable def nu {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (i : Idx n) : Measure (Blk T) :=
  Measure.pi (fun s => bm (B s i.1.1 i.1.2))

/-- The product law on the sample space. -/
noncomputable def PP {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) : Measure (Om n T) :=
  Measure.pi (nu B)

/-- Entries in `[0,1]`. -/
def Ent01 {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s i j, 0 ≤ B s i j ∧ B s i j ≤ 1

lemma nu_isProb {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (hB : Ent01 B) (i : Idx n) :
    IsProbabilityMeasure (nu B i) := by
  have : ∀ s, IsProbabilityMeasure (bm (B s i.1.1 i.1.2)) :=
    fun s => bm_isProb _ (hB s _ _).1 (hB s _ _).2
  unfold nu; infer_instance

lemma PP_isProb {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (hB : Ent01 B) :
    IsProbabilityMeasure (PP B) := by
  have := nu_isProb B hB
  unfold PP; infer_instance

/-- Forget the dummy diagonal blocks and read off an observation. -/
def Phi {n T : ℕ} (ω : Om n T) : Obs n T := fun t e => ω ⟨e.1, e.2.le⟩ t

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

/-- Embedding of strict pairs into the index set. -/
def emb {n : ℕ} (p : Pair n) : Idx n := ⟨p.1, p.2.le⟩

lemma emb_inj {n : ℕ} : Function.Injective (emb (n := n)) := by
  intro p q h
  apply Subtype.ext
  have := congrArg Subtype.val h
  simpa [emb] using this

lemma prod_Idx_eq {n : ℕ} {M : Type*} [CommMonoid M] (F : Idx n → M)
    (hF : ∀ i : Idx n, ¬ i.1.1 < i.1.2 → F i = 1) :
    ∏ i, F i = ∏ p : Pair n, F (emb p) := by
  rw [← Finset.prod_image (s := Finset.univ) (g := emb) (f := F)
    (fun a _ b _ h => emb_inj h)]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  apply hF
  intro hlt
  apply hi
  exact Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩

lemma Phi_preimage_singleton {n T : ℕ} (y : Obs n T) :
    Phi ⁻¹' {y} = Set.univ.pi (fun i : Idx n =>
      if h : i.1.1 < i.1.2 then ({fun s => y s ⟨i.1, h⟩} : Set (Blk T)) else Set.univ) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro rfl i
    split_ifs with h
    · simp only [Set.mem_singleton_iff]
      funext s
      rfl
    · trivial
  · intro H
    funext t e
    have := H ⟨e.1, e.2.le⟩
    rw [dif_pos e.2] at this
    simp only [Set.mem_singleton_iff] at this
    simp only [Phi]
    rw [this]

lemma PP_Phi_singleton {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (hB : Ent01 B)
    (y : Obs n T) : PP B (Phi ⁻¹' {y}) = ENNReal.ofReal (weight B y) := by
  have hν := nu_isProb B hB
  rw [Phi_preimage_singleton, PP, Measure.pi_pi]
  have h1 : ∀ i : Idx n, nu B i (if h : i.1.1 < i.1.2 then
      ({fun s => y s ⟨i.1, h⟩} : Set (Blk T)) else Set.univ) =
      if h : i.1.1 < i.1.2 then ∏ s, ENNReal.ofReal (bern (B s i.1.1 i.1.2) (y s ⟨i.1, h⟩))
      else 1 := by
    intro i
    split_ifs with h
    · have : ∀ s, IsProbabilityMeasure (bm (B s i.1.1 i.1.2)) :=
        fun s => bm_isProb _ (hB s _ _).1 (hB s _ _).2
      rw [nu, Measure.pi_singleton]
      simp [bm_singleton]
    · exact measure_univ
  simp_rw [h1]
  rw [prod_Idx_eq _ (fun i hi => by simp [hi])]
  have hb : ∀ (t : Fin T) (p : Pair n), 0 ≤ bern (B t p.1.1 p.1.2) (y t p) := fun t p => by
    unfold bern; split_ifs <;> linarith [hB t p.1.1 p.1.2]
  have hw : weight B y = ∏ p : Pair n, ∏ t, bern (B t p.1.1 p.1.2) (y t p) := by
    unfold weight; exact Finset.prod_comm
  rw [hw, ENNReal.ofReal_prod_of_nonneg (fun p _ => Finset.prod_nonneg (fun t _ => hb t p))]
  apply Finset.prod_congr rfl
  intro p _
  rw [ENNReal.ofReal_prod_of_nonneg (fun t _ => hb t p)]
  have : (emb p).1.1 < (emb p).1.2 := p.2
  rw [dif_pos this]
  rfl

lemma PP_real_Phi {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (hB : Ent01 B)
    (E : Obs n T → Prop) : (PP B).real (Phi ⁻¹' {y | E y}) = prob B E := by
  classical
  have hP := PP_isProb B hB
  have hS : ({y | E y} : Set (Obs n T)) = ↑(Finset.univ.filter E) := by ext; simp
  rw [hS, measureReal_def, ← sum_measure_preimage_singleton _ (fun _ _ => MeasurableSet.of_discrete)]
  simp_rw [PP_Phi_singleton B hB]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  unfold prob
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs
  · exact ENNReal.toReal_ofReal (by
      unfold weight; exact Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun p _ => by
        unfold bern; split_ifs <;> linarith [hB t p.1.1 p.1.2])
  · rfl

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

lemma card_lt (T t : ℕ) (htT : t ≤ T) :
    ((Finset.univ.filter (fun s : Fin T => (s : ℕ) < t)).card : ℝ) = t := by
  rw [Fin.card_filter_val_lt]; simp [htT]

lemma card_ge (T t : ℕ) (htT : t ≤ T) :
    ((Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ))).card : ℝ) = T - t := by
  have : (Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ))) =
      (Finset.univ.filter (fun s : Fin T => (s : ℕ) < t))ᶜ := by
    ext s; simp
  rw [this, Finset.card_compl, Fin.card_filter_val_lt, Fintype.card_fin, min_eq_right htT,
    Nat.cast_sub htT]

/-- The CUSUM weights: `ξ(t) = Σ_s c_s (Y^s − B^s)`. -/
noncomputable def cf (T t : ℕ) (s : Fin T) : ℝ :=
  if (s : ℕ) < t then Real.sqrt (t * ((T : ℝ) - t) / T) / t
  else -(Real.sqrt (t * ((T : ℝ) - t) / T) / ((T : ℝ) - t))

lemma sum_cf_sq (T t : ℕ) (ht1 : 1 ≤ t) (htT : t < T) : ∑ s : Fin T, cf T t s ^ 2 = 1 := by
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have ht : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have htT' : (t : ℝ) < T := by exact_mod_cast htT
  have hTt : (0 : ℝ) < T - t := by linarith
  have ha : 0 ≤ (t : ℝ) * (T - t) / T := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T => (s : ℕ) < t)]
  have e1 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), cf T t s ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t),
        (t * ((T : ℝ) - t) / T) / (t : ℝ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_filter] at hs
    simp only [cf, if_pos hs.2, div_pow, Real.sq_sqrt ha]
  have e2 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => ¬ (s : ℕ) < t), cf T t s ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)),
        (t * ((T : ℝ) - t) / T) / ((T : ℝ) - t) ^ 2 := by
    have : (Finset.univ.filter (fun s : Fin T => ¬ (s : ℕ) < t)) =
        Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)) := by ext; simp
    rw [this]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_filter] at hs
    simp only [cf, if_neg (not_lt.mpr hs.2), neg_sq, div_pow, Real.sq_sqrt ha]
  rw [e1, e2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_lt T t htT.le, card_ge T t htT.le]
  field_simp
  ring

lemma noise_apply {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (y : Obs n T) (t : ℕ)
    (ht1 : 1 ≤ t) (htT : t < T) (i j : Fin n) :
    CPDNetworks.Known.noise B y t i j = ∑ s, cf T t s * (obsMat y s i j - B s i j) := by
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  unfold CPDNetworks.Known.noise
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T => (s : ℕ) < t)]
  have : (Finset.univ.filter (fun s : Fin T => ¬ (s : ℕ) < t)) =
      Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)) := by ext; simp
  rw [this, Finset.mul_sum, Finset.mul_sum, mul_sub, Finset.mul_sum, Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_filter] at hs
    simp only [cf, if_pos hs.2]
    ring
  · apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_filter] at hs
    simp only [cf, if_neg (not_lt.mpr hs.2)]
    ring

/-- The symmetric index of an entry. -/
def ix {n : ℕ} (i j : Fin n) : Idx n := ⟨(min i j, max i j), min_le_max⟩

/-- The entry `ξ_e` as a function of the block of pair `e`. -/
noncomputable def xi {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (i : Idx n)
    (z : Blk T) : ℝ :=
  ∑ s, cf T t s * ((if z s then 1 else 0) - B s i.1.1 i.1.2)

/-- `C⁰`-type assumptions on `B`. -/
def Good {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Ent01 B ∧ (∀ s i j, B s i j = B s j i) ∧ ∀ s i, B s i i = 0

lemma noise_Phi {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (hB : Good B) (t : ℕ)
    (ht1 : 1 ≤ t) (htT : t < T) (ω : Om n T) (i j : Fin n) :
    CPDNetworks.Known.noise B (Phi ω) t i j =
      if i = j then 0 else xi B t (ix i j) (ω (ix i j)) := by
  rw [noise_apply B _ t ht1 htT]
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg h.ne]
    unfold xi
    apply Finset.sum_congr rfl
    intro s _
    have hm : min i j = i := min_eq_left h.le
    have hM : max i j = j := max_eq_right h.le
    congr 2
    · simp only [obsMat, Matrix.of_apply, dif_pos h, Phi]
      congr 3
      apply Subtype.ext
      simp [ix, hm, hM]
    · simp [ix, hm, hM]
  · subst h
    rw [if_pos rfl]
    apply Finset.sum_eq_zero
    intro s _
    simp [obsMat, hB.2.2 s i]
  · rw [if_neg h.ne']
    unfold xi
    apply Finset.sum_congr rfl
    intro s _
    have hm : min i j = j := min_eq_right h.le
    have hM : max i j = i := max_eq_left h.le
    congr 2
    · simp only [obsMat, Matrix.of_apply, dif_neg (not_lt.mpr h.le), dif_pos h, Phi]
      congr 3
      apply Subtype.ext
      simp [ix, hm, hM]
    · simp [ix, hm, hM, hB.2.1 s i j]

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

/-- One summand of `ξ`, as a function of one bit. -/
noncomputable def term (c b : ℝ) (x : Bool) : ℝ := c * ((if x then 1 else 0) - b)

lemma term_abs_le (c b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) (x : Bool) : |term c b x| ≤ |c| := by
  unfold term
  rw [abs_mul]
  have : |(if x then (1:ℝ) else 0) - b| ≤ 1 := by
    rw [abs_le]; split_ifs <;> constructor <;> linarith
  nlinarith [abs_nonneg c]

lemma integral_term (c b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : ∫ x, term c b x ∂(bm b) = 0 := by
  rw [integral_bm b h0 h1]; simp [term]; ring

lemma integral_term_sq (c b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    ∫ x, term c b x ^ 2 ∂(bm b) = c ^ 2 * (b * (1 - b)) := by
  rw [integral_bm b h0 h1 (fun x => term c b x ^ 2)]; simp [term]; ring

section
variable {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (hB : Ent01 B) (t : ℕ) (i : Idx n)

lemma xi_eq (z : Blk T) : xi B t i z = ∑ s, term (cf T t s) (B s i.1.1 i.1.2) (z s) := rfl

include hB in
lemma indep_terms : iIndepFun (fun s (z : Blk T) => term (cf T t s) (B s i.1.1 i.1.2) (z s)) (nu B i) := by
  have : ∀ s, IsProbabilityMeasure (bm (B s i.1.1 i.1.2)) :=
    fun s => bm_isProb _ (hB s _ _).1 (hB s _ _).2
  exact iIndepFun_pi (X := fun s x => term (cf T t s) (B s i.1.1 i.1.2) x)
    (fun s => Measurable.of_discrete.aemeasurable)

include hB in
lemma subG_term (s : Fin T) :
    HasSubgaussianMGF (fun z : Blk T => term (cf T t s) (B s i.1.1 i.1.2) (z s))
      ((‖|cf T t s| - -|cf T t s|‖₊ / 2) ^ 2) (nu B i) := by
  have hb := hB s i.1.1 i.1.2
  have hP := nu_isProb B hB i
  apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero Measurable.of_discrete.aemeasurable
  · exact Filter.Eventually.of_forall (fun z => abs_le.mp (term_abs_le _ _ hb.1 hb.2 _))
  · have : ∀ r, IsProbabilityMeasure (bm (B r i.1.1 i.1.2)) :=
      fun r => bm_isProb _ (hB r _ _).1 (hB r _ _).2
    have hmp := measurePreserving_eval (fun r => bm (B r i.1.1 i.1.2)) s
    have h := integral_map (μ := Measure.pi (fun r => bm (B r i.1.1 i.1.2)))
      (φ := fun z : Blk T => z s) Measurable.of_discrete.aemeasurable
      (f := fun x => term (cf T t s) (B s i.1.1 i.1.2) x)
      Measurable.of_discrete.aestronglyMeasurable
    rw [hmp.map_eq] at h
    rw [nu, ← h]
    exact integral_term _ _ hb.1 hb.2

lemma coeff_eq (c : ℝ) : (((‖|c| - -|c|‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = c ^ 2 := by
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, sub_neg_eq_add]
  rw [abs_of_nonneg (by positivity)]
  norm_num

include hB in
lemma hoeffding_xi (ht1 : 1 ≤ t) (htT : t < T) (K : ℝ) (hK : 0 ≤ K) :
    (nu B i).real {z | K ≤ |xi B t i z|} ≤ 2 * Real.exp (-K ^ 2 / 2) := by
  have hP := nu_isProb B hB i
  have hsum : ((∑ s ∈ (Finset.univ : Finset (Fin T)), (‖|cf T t s| - -|cf T t s|‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 := by
    rw [NNReal.coe_sum]; simp_rw [coeff_eq]; exact sum_cf_sq T t ht1 htT
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (indep_terms B hB t i) (s := Finset.univ)
    (fun s _ => subG_term B hB t i s) hK
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    ((indep_terms B hB t i).comp (fun _ x => -x) (fun _ => measurable_neg)) (s := Finset.univ)
    (fun s _ => (subG_term B hB t i s).neg) hK
  rw [hsum] at h1 h2
  have hsub : {z | K ≤ |xi B t i z|} ⊆ {z | K ≤ ∑ s ∈ Finset.univ, term (cf T t s) (B s i.1.1 i.1.2) (z s)} ∪
      {z | K ≤ ∑ s ∈ Finset.univ, (fun x => -x) (term (cf T t s) (B s i.1.1 i.1.2) (z s))} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, xi_eq] at hz
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    rcases le_abs'.mp hz with h | h
    · right; linarith
    · left; exact h
  calc (nu B i).real {z | K ≤ |xi B t i z|}
      ≤ (nu B i).real ({z | K ≤ ∑ s ∈ Finset.univ, term (cf T t s) (B s i.1.1 i.1.2) (z s)} ∪
      {z | K ≤ ∑ s ∈ Finset.univ, (fun x => -x) (term (cf T t s) (B s i.1.1 i.1.2) (z s))}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-K ^ 2 / (2 * 1)) + Real.exp (-K ^ 2 / (2 * 1)) := by
        gcongr
        simpa [Pi.neg_apply] using h2
    _ = 2 * Real.exp (-K ^ 2 / 2) := by ring_nf

end

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

section
variable {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (hB : Ent01 B) (t : ℕ) (i : Idx n)

include hB in
lemma integral_term_coord (s : Fin T) :
    ∫ z : Blk T, term (cf T t s) (B s i.1.1 i.1.2) (z s) ∂(nu B i) = 0 := by
  have hb := hB s i.1.1 i.1.2
  have : ∀ r, IsProbabilityMeasure (bm (B r i.1.1 i.1.2)) :=
    fun r => bm_isProb _ (hB r _ _).1 (hB r _ _).2
  have hmp := measurePreserving_eval (fun r => bm (B r i.1.1 i.1.2)) s
  have h := integral_map (μ := Measure.pi (fun r => bm (B r i.1.1 i.1.2)))
    (φ := fun z : Blk T => z s) Measurable.of_discrete.aemeasurable
    (f := fun x => term (cf T t s) (B s i.1.1 i.1.2) x)
    Measurable.of_discrete.aestronglyMeasurable
  rw [hmp.map_eq] at h
  rw [nu, ← h]
  exact integral_term _ _ hb.1 hb.2

include hB in
lemma integral_xi : ∫ z, xi B t i z ∂(nu B i) = 0 := by
  have hP := nu_isProb B hB i
  simp_rw [xi_eq]
  rw [integral_finsetSum _ (fun s _ => Integrable.of_finite)]
  exact Finset.sum_eq_zero (fun s _ => integral_term_coord B hB t i s)

include hB in
lemma integral_xi_sq :
    ∫ z, xi B t i z ^ 2 ∂(nu B i) = ∑ s, cf T t s ^ 2 * (B s i.1.1 i.1.2 * (1 - B s i.1.1 i.1.2)) := by
  have hP := nu_isProb B hB i
  have : ∀ r, IsProbabilityMeasure (bm (B r i.1.1 i.1.2)) :=
    fun r => bm_isProb _ (hB r _ _).1 (hB r _ _).2
  have hV := variance_sum_pi (μ := fun r => bm (B r i.1.1 i.1.2))
    (X := fun r x => term (cf T t r) (B r i.1.1 i.1.2) x) (fun r => MemLp.of_discrete)
  have hfun : (∑ r, fun ω : Blk T => term (cf T t r) (B r i.1.1 i.1.2) (ω r)) = xi B t i := by
    funext z; simp [xi_eq]
  rw [hfun, ← nu, variance_eq_integral Measurable.of_discrete.aemeasurable,
    integral_xi B hB t i] at hV
  simp only [sub_zero] at hV
  rw [hV]
  apply Finset.sum_congr rfl
  intro r _
  have hb := hB r i.1.1 i.1.2
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_term _ _ hb.1 hb.2]
  simp only [sub_zero]
  exact integral_term_sq _ _ hb.1 hb.2

end

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

/-- Truncation of `ξ` at level `K`. -/
noncomputable def tr {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (K : ℝ) (i : Idx n)
    (z : Blk T) : ℝ :=
  if |xi B t i z| < K then xi B t i z else 0

/-- Its mean. -/
noncomputable def mu {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (K : ℝ) (i : Idx n) : ℝ :=
  ∫ z, tr B t K i z ∂(nu B i)

section
variable {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (hB : Ent01 B) (t : ℕ) (K : ℝ) (i : Idx n)

lemma abs_tr_le (hK : 0 ≤ K) (z : Blk T) : |tr B t K i z| ≤ K := by
  unfold tr; split_ifs with h
  · exact h.le
  · simpa using hK

include hB in
lemma abs_mu_le (hK : 0 ≤ K) : |mu B t K i| ≤ K := by
  have hP := nu_isProb B hB i
  unfold mu
  calc |∫ z, tr B t K i z ∂(nu B i)| = ‖∫ z, tr B t K i z ∂(nu B i)‖ := (Real.norm_eq_abs _).symm
    _ ≤ K := (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun z => by
        rw [Real.norm_eq_abs]; exact abs_tr_le B t K i hK z))).trans (by simp)

lemma amgm_point (a x : ℝ) (ha : 0 < a) : |x| ≤ (a * x ^ 2 + 1 / a) / 2 := by
  have key : 2 * a * |x| ≤ a ^ 2 * x ^ 2 + 1 := by
    nlinarith [sq_nonneg (a * |x| - 1), sq_abs x]
  rw [show (a * x ^ 2 + 1 / a) / 2 = (a ^ 2 * x ^ 2 + 1) / (2 * a) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

include hB in
/-- The mean shift created by truncation is controlled by the tail probability. -/
lemma abs_mu_le_tail (ht1 : 1 ≤ t) (htT : t < T) (a : ℝ) (ha : 0 < a) :
    |mu B t K i| ≤ (a + (nu B i).real {z | K ≤ |xi B t i z|} / a) / 2 := by
  have hP := nu_isProb B hB i
  have hsq : ∫ z, xi B t i z ^ 2 ∂(nu B i) ≤ 1 := by
    rw [integral_xi_sq B hB t i]
    calc ∑ s, cf T t s ^ 2 * (B s i.1.1 i.1.2 * (1 - B s i.1.1 i.1.2)) ≤ ∑ s, cf T t s ^ 2 := by
          apply Finset.sum_le_sum
          intro s _
          have hb := hB s i.1.1 i.1.2
          have : B s i.1.1 i.1.2 * (1 - B s i.1.1 i.1.2) ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (cf T t s)]
      _ = 1 := sum_cf_sq T t ht1 htT
  have hmu : mu B t K i = ∫ z, (tr B t K i z - xi B t i z) ∂(nu B i) := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_xi B hB t i, sub_zero]; rfl
  set A := {z : Blk T | K ≤ |xi B t i z|}
  have hpt : ∀ z, |tr B t K i z - xi B t i z| ≤
      (a * xi B t i z ^ 2 + A.indicator (fun _ => (1:ℝ)) z / a) / 2 := by
    intro z
    unfold tr
    split_ifs with h
    · simp only [sub_self, abs_zero]
      have : A.indicator (fun _ => (1:ℝ)) z = 0 := by
        rw [Set.indicator_of_notMem]; simp only [A, Set.mem_ofPred_eq]; linarith
      rw [this]; simp; positivity
    · have : A.indicator (fun _ => (1:ℝ)) z = 1 := by
        rw [Set.indicator_of_mem]; simp only [A, Set.mem_ofPred_eq]; linarith
      rw [this, zero_sub, abs_neg]
      exact amgm_point a _ ha
  rw [hmu]
  calc |∫ z, (tr B t K i z - xi B t i z) ∂(nu B i)|
      ≤ ∫ z, |tr B t K i z - xi B t i z| ∂(nu B i) := abs_integral_le_integral_abs
    _ ≤ ∫ z, (a * xi B t i z ^ 2 + A.indicator (fun _ => (1:ℝ)) z / a) / 2 ∂(nu B i) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = (a * ∫ z, xi B t i z ^ 2 ∂(nu B i) + (nu B i).real A / a) / 2 := by
        rw [integral_div, integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
          integral_div, integral_indicator_const (1:ℝ) MeasurableSet.of_discrete, smul_eq_mul, mul_one]
    _ ≤ (a + (nu B i).real A / a) / 2 := by
        gcongr
        nlinarith

end

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

lemma opN_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B := by
  unfold matrixOpNorm
  rw [map_add, map_add]
  exact norm_add_le _ _

lemma opN_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matrixOpNorm A := by
  unfold matrixOpNorm; exact norm_nonneg _

/-- Crude bound: `‖A‖ ≤ n · max |A_ij|`. -/
lemma opN_le_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j, |A i j| ≤ c) : matrixOpNorm A ≤ n * c := by
  unfold matrixOpNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hrow : ∀ i, |(Matrix.toEuclideanLin A x) i| ≤ c * ∑ j, |x j| := by
    intro i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    calc |∑ j, A i j * (WithLp.ofLp x) j| ≤ ∑ j, |A i j * (WithLp.ofLp x) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, c * |x j| := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
      _ = c * ∑ j, |x j| := by rw [Finset.mul_sum]
  have hcs : (∑ j, |x j|) ^ 2 ≤ n * ∑ j, ‖x j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun j => |x j|)
    simpa [Real.norm_eq_abs, sq_abs] using this
  rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ n * c), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖(Matrix.toEuclideanLin A x) i‖ ^ 2 ≤ ∑ _i : Fin n, (c * ∑ j, |x j|) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hrow i) 2
    _ = n * c ^ 2 * (∑ j, |x j|) ^ 2 := by simp; ring
    _ ≤ n * c ^ 2 * (n * ∑ j, ‖x j‖ ^ 2) := by gcongr
    _ = (n * c) ^ 2 * ∑ j, ‖x j‖ ^ 2 := by ring

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

section
variable {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (K : ℝ)

/-- Truncated, recentred entry as a function of its block. -/
noncomputable def G (i : Idx n) (x : Blk T) : ℝ :=
  if i.1.1 = i.1.2 then 0 else tr B t K i x - mu B t K i

/-- The truncated, recentred noise matrix. -/
noncomputable def Wm (i j : Fin n) (ω : Om n T) : ℝ := G B t K (ix i j) (ω (ix i j))

lemma ix_comm {n : ℕ} (i j : Fin n) : ix i j = ix j i := by
  apply Subtype.ext; simp [ix, min_comm, max_comm]

lemma ix_self {n : ℕ} (p : Idx n) : ix p.1.1 p.1.2 = p := by
  apply Subtype.ext; simp [ix, min_eq_left p.2, max_eq_right p.2]

lemma Wm_symm (i j : Fin n) (ω : Om n T) : Wm B t K i j ω = Wm B t K j i ω := by
  simp [Wm, ix_comm i j]

lemma Wm_indep (hB : Ent01 B) :
    iIndepFun (fun p : {p : Fin n × Fin n // p.1 ≤ p.2} => Wm B t K p.1.1 p.1.2) (PP B) := by
  have := nu_isProb B hB
  have h : (fun p : {p : Fin n × Fin n // p.1 ≤ p.2} => Wm B t K p.1.1 p.1.2) =
      (fun p (ω : Om n T) => G B t K p (ω p)) := by
    funext p ω; simp [Wm, ix_self]
  rw [h]
  exact iIndepFun_pi (X := G B t K) (fun p => Measurable.of_discrete.aemeasurable)

lemma integral_coord (hB : Ent01 B) (k : Idx n) (f : Blk T → ℝ) :
    ∫ ω, f (ω k) ∂(PP B) = ∫ x, f x ∂(nu B k) := by
  have := nu_isProb B hB
  have hmp := measurePreserving_eval (nu B) k
  have h := integral_map (μ := PP B) (φ := fun ω : Om n T => ω k)
    Measurable.of_discrete.aemeasurable (f := f) Measurable.of_discrete.aestronglyMeasurable
  rw [PP, hmp.map_eq] at h
  rw [PP, h]

lemma Wm_centered (hB : Ent01 B) (i j : Fin n) : ∫ ω, Wm B t K i j ω ∂(PP B) = 0 := by
  have := nu_isProb B hB
  unfold Wm
  rw [integral_coord B hB (ix i j) (G B t K (ix i j))]
  unfold G
  split_ifs
  · simp
  · rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const]
    simp [mu]

lemma Wm_bound (hB : Ent01 B) (hK : 0 ≤ K) (i j : Fin n) (ω : Om n T) :
    |Wm B t K i j ω| ≤ 2 * K := by
  unfold Wm G
  split_ifs
  · simp; linarith
  · calc |tr B t K (ix i j) (ω (ix i j)) - mu B t K (ix i j)|
        ≤ |tr B t K (ix i j) (ω (ix i j))| + |mu B t K (ix i j)| := abs_sub _ _
      _ ≤ K + K := add_le_add (abs_tr_le B t K _ hK _) (abs_mu_le B hB t K _ hK)
      _ = 2 * K := by ring

lemma Wm_variance (hB : Good B) (ht1 : 1 ≤ t) (htT : t < T) (i j : Fin n) :
    variance (Wm B t K i j) (PP B) ≤ if i = j then 0 else ∑ s, cf T t s ^ 2 * B s i j := by
  have hE := hB.1
  have := nu_isProb B hE
  have hPP := PP_isProb B hE
  set k := ix i j
  have hmap : variance (Wm B t K i j) (PP B) = variance (G B t K k) (nu B k) := by
    have hmp := measurePreserving_eval (nu B) k
    have := variance_map (μ := PP B) (X := G B t K k) (Y := fun ω : Om n T => ω k)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    rw [PP, hmp.map_eq] at this
    rw [this]; rfl
  rw [hmap]
  split_ifs with hij
  · have hk : k.1.1 = k.1.2 := by simp [k, ix, hij]
    have : G B t K k = fun _ => 0 := by funext x; simp [G, hk]
    rw [this]; exact (variance_zero (nu B k)).le
  · have hk : k.1.1 ≠ k.1.2 := by
      simp only [k, ix]
      intro h
      rcases le_total i j with h' | h'
      · rw [min_eq_left h', max_eq_right h'] at h; exact hij h
      · rw [min_eq_right h', max_eq_left h'] at h; exact hij h.symm
    have hG : G B t K k = fun x => tr B t K k x - mu B t K k := by funext x; simp [G, hk]
    rw [hG, variance_sub_const Measurable.of_discrete.aestronglyMeasurable]
    calc variance (tr B t K k) (nu B k) ≤ ∫ x, (tr B t K k ^ 2) x ∂(nu B k) :=
          variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable
      _ ≤ ∫ x, xi B t k x ^ 2 ∂(nu B k) := by
          apply integral_mono Integrable.of_finite Integrable.of_finite
          intro x
          simp only [Pi.pow_apply, tr]
          split_ifs
          · exact le_rfl
          · simp; positivity
      _ = ∑ s, cf T t s ^ 2 * (B s k.1.1 k.1.2 * (1 - B s k.1.1 k.1.2)) := integral_xi_sq B hE t k
      _ ≤ ∑ s, cf T t s ^ 2 * B s i j := by
          apply Finset.sum_le_sum
          intro s _
          have hb := hE s k.1.1 k.1.2
          have hsym : B s k.1.1 k.1.2 = B s i j := by
            simp only [k, ix]
            rcases le_total i j with h' | h'
            · rw [min_eq_left h', max_eq_right h']
            · rw [min_eq_right h', max_eq_left h', hB.2.1]
          rw [hsym] at hb ⊢
          have : B s i j * (1 - B s i j) ≤ B s i j := by nlinarith
          exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

end

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

/-- The variance proxy `σ̃²` of Lemma 12 written with the CUSUM weights. -/
lemma sum_cf_norm (T t : ℕ) (ht1 : 1 ≤ t) (htT : t < T) (N : Fin T → ℝ) :
    ∑ s, cf T t s ^ 2 * N s = (t * ((T : ℝ) - t) / T) *
      (((t : ℝ)⁻¹) ^ 2 * ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), N s +
        (((T : ℝ) - t)⁻¹) ^ 2 * ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), N s) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have ht : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have htT' : (t : ℝ) < T := by exact_mod_cast htT
  have ha : 0 ≤ (t : ℝ) * (T - t) / T := div_nonneg (mul_nonneg ht.le (by linarith)) hT.le
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T => (s : ℕ) < t)]
  have : (Finset.univ.filter (fun s : Fin T => ¬ (s : ℕ) < t)) =
      Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)) := by ext; simp
  rw [this, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro s hs; rw [Finset.mem_filter] at hs
    simp only [cf, if_pos hs.2, div_pow, Real.sq_sqrt ha]; ring
  · apply Finset.sum_congr rfl; intro s hs; rw [Finset.mem_filter] at hs
    simp only [cf, if_neg (not_lt.mpr hs.2), neg_sq, div_pow, Real.sq_sqrt ha]
    have hTt : (T : ℝ) - t ≠ 0 := by linarith
    field_simp

lemma row_le_norm1inf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, M i j = M j i)
    (hnn : ∀ i j, 0 ≤ M i j) (i : Fin n) : ∑ j, M i j ≤ norm1inf M := by
  unfold norm1inf
  have : ∑ j, M i j = ∑ j, |M j i| := by
    apply Finset.sum_congr rfl; intro j _; rw [hsym, abs_of_nonneg (hnn j i)]
  rw [this]
  exact le_ciSup (f := fun c => ∑ r, |M r c|) (Set.finite_range _).bddAbove i

section
variable {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (K : ℝ)

lemma sigma_le (hB : Good B) (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htT : t < T) :
    (⨆ i, Real.sqrt (∑ j, variance (Wm B t K i j) (PP B))) ≤
      Real.sqrt (t * ((T : ℝ) - t) / T) *
        Real.sqrt (((t : ℝ)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), norm1inf (B s) +
          (((T : ℝ) - t)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), norm1inf (B s)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have ht : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have htT' : (t : ℝ) < T := by exact_mod_cast htT
  rw [← Real.sqrt_mul (div_nonneg (mul_nonneg ht.le (by linarith)) hT.le),
    ← sum_cf_norm T t ht1 htT]
  apply ciSup_le
  intro i
  apply Real.sqrt_le_sqrt
  calc ∑ j, variance (Wm B t K i j) (PP B)
      ≤ ∑ j, (if i = j then 0 else ∑ s, cf T t s ^ 2 * B s i j) :=
        Finset.sum_le_sum (fun j _ => Wm_variance B t K hB ht1 htT i j)
    _ ≤ ∑ j, ∑ s, cf T t s ^ 2 * B s i j := by
        apply Finset.sum_le_sum; intro j _
        split_ifs
        · exact Finset.sum_nonneg (fun s _ => mul_nonneg (sq_nonneg _) (hB.1 s i j).1)
        · exact le_rfl
    _ = ∑ s, cf T t s ^ 2 * ∑ j, B s i j := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ s, cf T t s ^ 2 * norm1inf (B s) := by
        apply Finset.sum_le_sum; intro s _
        exact mul_le_mul_of_nonneg_left
          (row_le_norm1inf (B s) (hB.2.1 s) (fun a b => (hB.1 s a b).1) i) (sq_nonneg _)

/-- The mean matrix. -/
noncomputable def Mmu : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else mu B t K (ix i j)

lemma noise_decomp (hB : Good B) (ht1 : 1 ≤ t) (htT : t < T) (ω : Om n T)
    (hgood : ∀ k : Idx n, k.1.1 ≠ k.1.2 → |xi B t k (ω k)| < K) :
    CPDNetworks.Known.noise B (Phi ω) t = Matrix.of (fun i j => Wm B t K i j ω) + Mmu B t K := by
  ext i j
  rw [noise_Phi B hB t ht1 htT ω i j]
  simp only [Matrix.add_apply, Matrix.of_apply, Mmu, Wm, G]
  by_cases hij : i = j
  · subst hij; simp [ix]
  · have hk : (ix i j).1.1 ≠ (ix i j).1.2 := by
      simp only [ix]
      intro h
      rcases le_total i j with h' | h'
      · rw [min_eq_left h', max_eq_right h'] at h; exact hij h
      · rw [min_eq_right h', max_eq_left h'] at h; exact hij h.symm
    rw [if_neg hij, if_neg hk, if_neg hij, tr, if_pos (hgood _ hk)]
    ring

end

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.L12

open CPDNetworks.Lower

section
variable {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (K : ℝ)

lemma PP_coord_real (hB : Ent01 B) (k : Idx n) (S : Set (Blk T)) :
    (PP B).real {ω | ω k ∈ S} = (nu B k).real S := by
  have := nu_isProb B hB
  have hmp := measurePreserving_eval (nu B) k
  rw [measureReal_def, measureReal_def, PP]
  congr 1
  exact hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet

lemma card_Idx_le (n : ℕ) : (Fintype.card (Idx n) : ℝ) ≤ (n : ℝ) ^ 2 := by
  have : Fintype.card (Idx n) ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
  rw [Fintype.card_prod, Fintype.card_fin] at this
  rw [sq]; exact_mod_cast this

lemma bad1_le (hB : Ent01 B) (ht1 : 1 ≤ t) (htT : t < T) (hK : 0 ≤ K) :
    (PP B).real {ω | ∃ k : Idx n, k.1.1 ≠ k.1.2 ∧ K ≤ |xi B t k (ω k)|} ≤
      (n : ℝ) ^ 2 * (2 * Real.exp (-K ^ 2 / 2)) := by
  have hP := PP_isProb B hB
  calc (PP B).real {ω | ∃ k : Idx n, k.1.1 ≠ k.1.2 ∧ K ≤ |xi B t k (ω k)|}
      ≤ (PP B).real (⋃ k : Idx n, {ω | ω k ∈ {z | K ≤ |xi B t k z|}}) := by
        apply measureReal_mono _ (measure_ne_top _ _)
        intro ω ⟨k, _, hk⟩
        exact Set.mem_iUnion.mpr ⟨k, hk⟩
    _ ≤ ∑ k : Idx n, (PP B).real {ω | ω k ∈ {z | K ≤ |xi B t k z|}} :=
        measureReal_iUnion_fintype_le _
    _ = ∑ k : Idx n, (nu B k).real {z | K ≤ |xi B t k z|} := by
        simp_rw [PP_coord_real B hB]
    _ ≤ ∑ _k : Idx n, 2 * Real.exp (-K ^ 2 / 2) :=
        Finset.sum_le_sum (fun k _ => hoeffding_xi B hB t k ht1 htT K hK)
    _ = (Fintype.card (Idx n) : ℝ) * (2 * Real.exp (-K ^ 2 / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-K ^ 2 / 2)) := by
        gcongr; exact card_Idx_le n

end

end CPDNetworks.Unknown.L12


open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
open HighDimProb.RandomMatrices

open CPDNetworks.Lower CPDNetworks.Unknown.L12 in
theorem solution : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ C : ℝ, 0 < C ∧ CPDNetworks.Known.IsNoiseConst ε C := by
  intro ε hε hε2
  obtain ⟨cε, hcε, H⟩ := CPDNetworks.Unknown.proposition_11 ε hε hε2
  refine ⟨4 * Real.sqrt cε + 2, by positivity, ?_⟩
  intro n T t B δ hBs ht1 htT hδ0 hδ1
  have hB : Good B := by
    refine ⟨fun s i j => (hBs s).1.2 i j, fun s i j => ?_, fun s i => (hBs s).2 i⟩
    have h := (hBs s).1.1
    exact h.apply j i
  have hPP := PP_isProb B hB.1
  -- the event of Lemma 12
  set σt := Real.sqrt (t * ((T : ℝ) - t) / T) *
        Real.sqrt (((t : ℝ)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < t), norm1inf (B s) +
          (((T : ℝ) - t)⁻¹) ^ 2 *
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => t ≤ (s : ℕ)), norm1inf (B s)) with hσt
  have hσt0 : 0 ≤ σt := by positivity
  suffices hs : 1 - δ < prob B (fun y => matrixOpNorm (CPDNetworks.Known.noise B y t) ≤
      2 * Real.sqrt 2 * (1 + ε) * σt + (4 * Real.sqrt cε + 2) * Real.log (2 * n / δ)) by
    convert hs using 4 with y
    rw [hσt]; ring
  rw [← PP_real_Phi B hB.1]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- empty matrices
    subst hn
    have hall : Phi ⁻¹' {y : Obs 0 T | matrixOpNorm (CPDNetworks.Known.noise B y t) ≤
        2 * Real.sqrt 2 * (1 + ε) * σt + (4 * Real.sqrt cε + 2) * Real.log (2 * (0:ℕ) / δ)} =
        Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h0 := opN_le_entries (CPDNetworks.Known.noise B (Phi ω) t) 0 le_rfl (fun i => i.elim0)
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.log_zero] at h0 ⊢
      have : 0 ≤ 2 * Real.sqrt 2 * (1 + ε) * σt := by positivity
      linarith
    rw [hall, probReal_univ]
    linarith
  -- main case
  have hn1 : 1 ≤ n := hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log (2 * n / δ) with hLdef
  have h2nδ : 2 ≤ 2 * n / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2nδ
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLpos : 0 < L := by linarith
  set K := 2 * Real.sqrt L with hKdef
  have hK : 0 < K := by positivity
  have hK2 : K ^ 2 = 4 * L := by rw [hKdef, mul_pow, Real.sq_sqrt hLpos.le]; norm_num
  have hexpL : Real.exp (-L) = δ / (2 * n) := by
    rw [Real.exp_neg, hLdef, Real.exp_log (by positivity)]; field_simp
  have hexp2 : Real.exp (-K ^ 2 / 2) = (δ / (2 * n)) ^ 2 := by
    rw [hK2, show -(4 * L) / 2 = -L + -L by ring, Real.exp_add, hexpL]; ring
  -- bad event 1: some entry is large
  set Bad1 := {ω : Om n T | ∃ k : Idx n, k.1.1 ≠ k.1.2 ∧ K ≤ |xi B t k (ω k)|}
  have hBad1 : (PP B).real Bad1 ≤ δ ^ 2 / 2 := by
    calc (PP B).real Bad1 ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-K ^ 2 / 2)) :=
          bad1_le B t K hB.1 ht1 htT hK.le
      _ = δ ^ 2 / 2 := by rw [hexp2]; field_simp
  -- the mean matrix is small
  have hmu : ∀ k : Idx n, |mu B t K k| ≤ 1 / n := by
    intro k
    have ha : 0 < δ / n := by positivity
    have h1 := abs_mu_le_tail B hB.1 t K k ht1 htT (δ / n) ha
    have h2 := hoeffding_xi B hB.1 t k ht1 htT K hK.le
    rw [hexp2] at h2
    calc |mu B t K k| ≤ (δ / n + (nu B k).real {z | K ≤ |xi B t k z|} / (δ / n)) / 2 := h1
      _ ≤ (δ / n + 2 * (δ / (2 * n)) ^ 2 / (δ / n)) / 2 := by gcongr
      _ = 3 * δ / (4 * n) := by field_simp; ring
      _ ≤ 1 / n := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hM : matrixOpNorm (Mmu B t K) ≤ 1 := by
    have := opN_le_entries (Mmu B t K) (1 / n) (by positivity) (by
      intro i j; simp only [Mmu, Matrix.of_apply]; split_ifs
      · simp
      · exact hmu _)
    rwa [mul_one_div_cancel (by positivity)] at this
  -- bad event 2: Proposition 11
  set σW := ⨆ i, Real.sqrt (∑ j, variance (Wm B t K i j) (PP B)) with hσW
  set x := 4 * Real.sqrt cε * L with hxdef
  have hx0 : 0 ≤ x := by positivity
  have h11 := H n (PP B) (Wm B t K) (2 * K) hn1 (fun _ _ => Measurable.of_discrete)
    (Wm_symm B t K) (Wm_indep B t K hB.1) (Wm_centered B t K hB.1) (by positivity)
    (fun i j => Filter.Eventually.of_forall (Wm_bound B t K hB.1 hK.le i j)) x hx0
  set Bad2 := {w : Om n T | 2 * Real.sqrt 2 * (1 + ε) * σW + x ≤
      matrixOpNorm (Matrix.of fun i j => Wm B t K i j w)}
  have hBad2 : (PP B).real Bad2 ≤ δ / 2 := by
    have hxx : -x ^ 2 / (cε * (2 * K) ^ 2) = -L := by
      rw [hxdef, mul_pow, mul_pow, Real.sq_sqrt hcε.le, mul_pow, hK2]
      field_simp; ring
    rw [measureReal_def]
    calc ((PP B) Bad2).toReal ≤ n * Real.exp (-x ^ 2 / (cε * (2 * K) ^ 2)) := h11
      _ = δ / 2 := by rw [hxx, hexpL]; field_simp
  -- on the good event the bound holds
  have hσ := sigma_le B t K hB hn1 ht1 htT
  have hsub : (Bad1 ∪ Bad2)ᶜ ⊆ Phi ⁻¹' {y : Obs n T | matrixOpNorm (CPDNetworks.Known.noise B y t) ≤
        2 * Real.sqrt 2 * (1 + ε) * σt + (4 * Real.sqrt cε + 2) * L} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    obtain ⟨h1, h2⟩ := hω
    have hgood : ∀ k : Idx n, k.1.1 ≠ k.1.2 → |xi B t k (ω k)| < K := by
      intro k hk; by_contra hc; exact h1 ⟨k, hk, not_lt.mp hc⟩
    have hW : matrixOpNorm (Matrix.of fun i j => Wm B t K i j ω) < 2 * Real.sqrt 2 * (1 + ε) * σW + x := by
      by_contra hc; exact h2 (not_lt.mp hc)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [noise_decomp B t K hB ht1 htT ω hgood]
    have hc : 0 ≤ 2 * Real.sqrt 2 * (1 + ε) := by positivity
    calc matrixOpNorm (Matrix.of (fun i j => Wm B t K i j ω) + Mmu B t K)
        ≤ matrixOpNorm (Matrix.of fun i j => Wm B t K i j ω) + matrixOpNorm (Mmu B t K) := opN_add _ _
      _ ≤ 2 * Real.sqrt 2 * (1 + ε) * σW + x + 1 := by linarith
      _ ≤ 2 * Real.sqrt 2 * (1 + ε) * σt + (4 * Real.sqrt cε + 2) * L := by
          have := mul_le_mul_of_nonneg_left hσ hc
          rw [hxdef]; nlinarith
  calc 1 - δ < 1 - (δ ^ 2 / 2 + δ / 2) := by nlinarith
    _ ≤ 1 - (PP B).real (Bad1 ∪ Bad2) := by
        have := measureReal_union_le (μ := PP B) Bad1 Bad2
        linarith
    _ = (PP B).real (Bad1 ∪ Bad2)ᶜ := by rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
