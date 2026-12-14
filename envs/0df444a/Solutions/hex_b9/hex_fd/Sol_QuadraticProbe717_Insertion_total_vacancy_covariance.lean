-- Prove2me | solution 1 for QuadraticProbe717.Insertion.total_vacancy_covariance
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:46:42.068178+00:00
-- url     : https://prove2.me/submissions/7bb7564e-d7a2-4399-80b3-46de07701181

import Definitions.hex_3f.hex_ec.Def_QuadraticProbe717_Insertion_laws

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace QuadraticProbe717.Insertion

lemma mem_probeOffsets (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (y : ZMod n) :
    y ∈ probeOffsets n π := by
  show y ∈ (let squares := (List.range n).map (fun i => (i : ZMod n) ^ 2);
    squares ++ ((List.ofFn (fun i : Fin n => π (i.val : ZMod n))).filter
      (fun x => decide (x ∉ squares))))
  simp only [List.mem_append, List.mem_filter]
  by_cases hy : y ∈ (List.range n).map (fun i => (i : ZMod n) ^ 2)
  · exact Or.inl hy
  · right
    refine ⟨?_, ?_⟩
    · rw [List.mem_ofFn]
      refine ⟨⟨(π.symm y).val, (π.symm y).val_lt⟩, ?_⟩
      show π (((π.symm y).val : ZMod n)) = y
      rw [ZMod.natCast_zmod_val]
      simp
    · rw [decide_eq_true_eq]
      exact hy

lemma mem_probeList (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (h y : ZMod n) :
    y ∈ probeList n π h := by
  unfold probeList
  rw [List.mem_map]
  exact ⟨y - h, mem_probeOffsets n π (y - h), by simp⟩

lemma insertAlong_card_of_ne_univ {α : Type*} [DecidableEq α] [Fintype α] (A : Finset α)
    (L : List α) (hL : ∀ y, y ∈ L) (hA : A ≠ Finset.univ) :
    (insertAlong A L).card = A.card + 1 := by
  unfold insertAlong
  obtain ⟨x, hxL, hxA⟩ : ∃ x ∈ L, x ∉ A := by
    by_contra hc
    push Not at hc
    exact hA (Finset.eq_univ_of_forall (fun y => hc y (hL y)))
  have hsome : (L.find? (fun x => decide (x ∉ A))).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨x, hxL, by simp [hxA]⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
  rw [hz]
  have hzA : z ∉ A := by
    have h := List.find?_some hz
    simpa using h
  rw [Finset.card_insert_of_notMem hzA]

lemma insertAlong_of_univ {α : Type*} [DecidableEq α] [Fintype α] (L : List α) :
    insertAlong (Finset.univ : Finset α) L = Finset.univ := by
  unfold insertAlong
  have hnone : L.find? (fun x => decide (x ∉ (Finset.univ : Finset α))) = none := by
    rw [← Option.not_isSome_iff_eq_none]
    simp [List.find?_isSome]
  rw [hnone]

lemma foldl_insert_card (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (A : Finset (ZMod n))
    (hashes : List (ZMod n)) :
    (hashes.foldl (fun A h => insertAlong A (probeList n π h)) A).card
      = min (A.card + hashes.length) n := by
  induction hashes generalizing A with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    exact (Nat.min_eq_left (by simpa using Finset.card_le_univ A)).symm
  | cons h hs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hA : A = Finset.univ
    · subst hA
      rw [insertAlong_of_univ]
      simp
    · rw [insertAlong_card_of_ne_univ A _ (fun y => mem_probeList n π h y) hA]
      have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
      have hne : A.card ≠ n := fun hc => hA (Finset.eq_univ_of_card A (by simpa using hc))
      have hcard : A.card < n := by omega
      congr 1
      omega

lemma occupied_card (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (hashes : List (ZMod n)) :
    (occupied n π hashes).card = min hashes.length n := by
  unfold occupied
  rw [foldl_insert_card]
  simp

lemma find_map_image {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (L : List α)
    (f : α → β) (hf : Function.Injective f) :
    (L.map f).find? (fun x => decide (x ∉ A.image f))
      = (L.find? (fun x => decide (x ∉ A))).map f := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    have hyf : (f y ∈ A.image f) ↔ y ∈ A := by
      constructor
      · intro h
        obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp h
        have : a = y := hf hfa
        rwa [this] at ha
      · intro h
        exact Finset.mem_image.mpr ⟨y, h, rfl⟩
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases hy : y ∈ A
    · have hd : decide (f y ∉ A.image f) = false := by simp [hyf.mpr hy]
      have hd' : decide (y ∉ A) = false := by simp [hy]
      simp only [hd, hd', Bool.false_eq_true, if_false, Option.map_none]
      exact ih
    · have hd : decide (f y ∉ A.image f) = true := by simp [hyf.not.mpr hy]
      have hd' : decide (y ∉ A) = true := by simp [hy]
      simp only [hd, hd', if_true, Option.map_some]

lemma insertAlong_image {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (L : List α)
    (f : α → β) (hf : Function.Injective f) :
    insertAlong (A.image f) (L.map f) = (insertAlong A L).image f := by
  unfold insertAlong
  rw [find_map_image A L f hf]
  cases h : L.find? (fun x => decide (x ∉ A)) with
  | none => simp
  | some x => simp [Finset.image_insert]

lemma probeList_shift (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (h t : ZMod n) :
    probeList n π (h + t) = (probeList n π h).map (· + t) := by
  unfold probeList
  rw [List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  abel

lemma add_right_inj {n : ℕ} (t : ZMod n) : Function.Injective (· + t : ZMod n → ZMod n) :=
  fun a b hab => add_right_cancel_iff.mp hab

lemma foldl_shift (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (t : ZMod n) (A : Finset (ZMod n))
    (hashes : List (ZMod n)) :
    (hashes.map (· + t)).foldl (fun A h => insertAlong A (probeList n π h)) (A.image (· + t))
      = (hashes.foldl (fun A h => insertAlong A (probeList n π h)) A).image (· + t) := by
  induction hashes generalizing A with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [probeList_shift, insertAlong_image _ _ _ (add_right_inj t)]
    exact ih _

lemma occupied_shift (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (t : ZMod n)
    (hashes : List (ZMod n)) :
    occupied n π (hashes.map (· + t)) = (occupied n π hashes).image (· + t) := by
  unfold occupied
  simpa using foldl_shift n π t ∅ hashes

lemma uniform_shift (n m : ℕ) [NeZero n] (t : ZMod n) :
    (uniformHashes n m).map (fun h : Fin m → ZMod n => fun i => h i + t)
      = uniformHashes n m := by
  apply PMF.ext
  intro s
  unfold uniformHashes
  rw [PMF.map_apply]
  rw [tsum_eq_single (fun i => s i - t)]
  · simp [PMF.uniformOfFintype_apply]
  · intro b hb
    have hne : (fun i => b i + t) ≠ s := by
      intro hcon
      apply hb
      funext i
      have hi : b i + t = s i := congrFun hcon i
      exact eq_sub_iff_add_eq.mpr hi
    rw [if_neg (fun h => hne h.symm)]

lemma occupiedPMF_map_shift (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (t : ZMod n) :
    (occupiedPMF n m π).map (fun A : Finset (ZMod n) => A.image (· + t))
      = occupiedPMF n m π := by
  have hcomp : (fun A : Finset (ZMod n) => A.image (· + t))
        ∘ (fun h : Fin m → ZMod n => occupied n π (List.ofFn h))
      = (fun h : Fin m → ZMod n => occupied n π (List.ofFn h))
        ∘ (fun h : Fin m → ZMod n => fun i => h i + t) := by
    funext h
    show (occupied n π (List.ofFn h)).image (· + t)
        = occupied n π (List.ofFn (fun i => h i + t))
    rw [← occupied_shift, List.map_ofFn]
    rfl
  unfold occupiedPMF
  rw [PMF.map_comp, hcomp, ← PMF.map_comp, uniform_shift]

instance (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (rate : ℝ≥0) :
    IsProbabilityMeasure (poissonState n π rate) := by
  constructor
  unfold poissonState
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ m : ℕ, ((poissonMeasure rate {m}) • (occupiedPMF n m π).toMeasure) Set.univ
      = poissonMeasure rate {m} := by
    intro m
    simp
  rw [tsum_congr hterm]
  have h := tsum_measure_preimage_singleton (μ := poissonMeasure rate) (f := id)
    (s := Set.univ) Set.countable_univ (fun y _ => MeasurableSet.singleton y)
  rw [← (Equiv.Set.univ ℕ).tsum_eq]
  simpa using h

lemma poissonState_map_shift (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (rate : ℝ≥0) (t : ZMod n) :
    (poissonState n π rate).map (fun A : Finset (ZMod n) => A.image (· + t))
      = poissonState n π rate := by
  unfold poissonState
  rw [MeasureTheory.Measure.map_sum Measurable.of_discrete.aemeasurable]
  congr 1
  funext m
  rw [Measure.map_smul, PMF.toMeasure_map _ _ Measurable.of_discrete, occupiedPMF_map_shift]

noncomputable def totalVac (n : ℕ) [NeZero n] (A : Finset (ZMod n)) : ℝ :=
  (n : ℝ) - (A.card : ℝ)

lemma vacancy_sum_card (n : ℕ) [NeZero n] (A : Finset (ZMod n)) :
    ∑ r : ZMod n, vacancy n r A = totalVac n A := by
  unfold vacancy totalVac
  have h1 : ∀ r : ZMod n, (if r ∈ A then (0:ℝ) else 1) = (if r ∉ A then 1 else 0) := by
    intro r
    by_cases hr : r ∈ A <;> simp [hr]
  rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_boole]
  have h2 : (Finset.univ.filter (fun r : ZMod n => r ∉ A)) = Finset.univ \ A := by
    ext r
    simp
  have hcard : (Finset.univ \ A).card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, ZMod.card n]
  rw [h2, hcard, Nat.cast_sub (by simpa using Finset.card_le_univ A)]

lemma memLp_of_bounded_Icc (n : ℕ) [NeZero n] (μ : Measure (Finset (ZMod n))) [IsFiniteMeasure μ]
    (f : Finset (ZMod n) → ℝ) (a b : ℝ) (hf : ∀ A, f A ∈ Set.Icc a b) (p : ENNReal) :
    MemLp f p μ :=
  memLp_of_bounded (ae_of_all μ hf) Measurable.of_discrete.aestronglyMeasurable p

lemma memLp_vacancy (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (rate : ℝ≥0) (r : ZMod n) :
    MemLp (vacancy n r) 2 (poissonState n π rate) := by
  apply memLp_of_bounded_Icc n _ _ 0 1
  intro A
  unfold vacancy
  by_cases h : r ∈ A <;> simp [h]

lemma memLp_totalVac (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (rate : ℝ≥0) :
    MemLp (totalVac n) 2 (poissonState n π rate) := by
  apply memLp_of_bounded_Icc n _ _ 0 n
  intro A
  unfold totalVac
  constructor
  · have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
    have hcast : (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith
  · have hnn : (0:ℝ) ≤ (A.card : ℝ) := by positivity
    have hn : (0:ℝ) ≤ (n : ℝ) := by positivity
    linarith

lemma totalVac_eq_sum (n : ℕ) [NeZero n] :
    totalVac n = ∑ r : ZMod n, vacancy n r := by
  funext A
  rw [Finset.sum_apply, vacancy_sum_card]

lemma cov_comp_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Ω → Ω)
    (hΦ : Measurable Φ) (hμ : μ.map Φ = μ) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    covariance (f ∘ Φ) (g ∘ Φ) μ = covariance f g μ := by
  have e1 : (∫ ω, (f ∘ Φ) ω ∂μ) = ∫ ω, f ω ∂(μ.map Φ) :=
    (integral_map hΦ.aemeasurable hf.aestronglyMeasurable).symm
  have e2 : (∫ ω, (g ∘ Φ) ω ∂μ) = ∫ ω, g ω ∂(μ.map Φ) :=
    (integral_map hΦ.aemeasurable hg.aestronglyMeasurable).symm
  have hH : AEStronglyMeasurable
      (fun y => (f y - ∫ x, f x ∂(μ.map Φ)) * (g y - ∫ x, g x ∂(μ.map Φ))) (μ.map Φ) :=
    ((hf.sub_const _).mul (hg.sub_const _)).aestronglyMeasurable
  have key : ∀ ω, ((f ∘ Φ) ω - ∫ x, (f ∘ Φ) x ∂μ) * ((g ∘ Φ) ω - ∫ x, (g ∘ Φ) x ∂μ)
      = (fun y => (f y - ∫ x, f x ∂(μ.map Φ)) * (g y - ∫ x, g x ∂(μ.map Φ))) (Φ ω) := by
    intro ω
    rw [e1, e2]
    simp only [Function.comp_apply]
  unfold covariance
  rw [integral_congr_ae (ae_of_all μ key), ← integral_map hΦ.aemeasurable hH, hμ]

lemma totalVac_shift (n : ℕ) [NeZero n] (t : ZMod n) (A : Finset (ZMod n)) :
    totalVac n (A.image (· + t)) = totalVac n A := by
  unfold totalVac
  rw [Finset.card_image_of_injective A (fun a b hab => add_right_cancel_iff.mp hab)]

lemma vacancy_comp_shift (n : ℕ) [NeZero n] (t : ZMod n) (A : Finset (ZMod n)) :
    vacancy n 0 (A.image (· + t)) = vacancy n (-t) A := by
  unfold vacancy
  by_cases h : (-t) ∈ A
  · have h0 : (0 : ZMod n) ∈ A.image (· + t) := by
      apply Finset.mem_image.mpr
      exact ⟨-t, h, by simp⟩
    simp [h, h0]
  · have h0 : (0 : ZMod n) ∉ A.image (· + t) := by
      intro hm
      obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp hm
      apply h
      have hat' : a = -t := by
        have hcc := congrArg (· + (-t)) hat
        simpa using hcc
      rwa [hat'] at ha
    simp [h, h0]

lemma cov_vacancy_total_eq (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (rate : ℝ≥0) (r : ZMod n) :
    covariance (vacancy n r) (totalVac n) (poissonState n π rate)
      = covariance (vacancy n 0) (totalVac n) (poissonState n π rate) := by
  have h1 : (vacancy n r) = (vacancy n 0) ∘ (fun A : Finset (ZMod n) => A.image (· + (-r))) := by
    funext A
    rw [Function.comp_apply, vacancy_comp_shift]
    simp
  have h2 : totalVac n = (totalVac n) ∘ (fun A : Finset (ZMod n) => A.image (· + (-r))) := by
    funext A
    rw [Function.comp_apply, totalVac_shift]
  rw [h1]
  nth_rewrite 1 [h2]
  exact cov_comp_map _ _ Measurable.of_discrete
    (poissonState_map_shift n π rate (-r)) _ _ Measurable.of_discrete Measurable.of_discrete

lemma sum_cov_eq_var_div (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (rate : ℝ≥0) :
    ∑ r : ZMod n, covariance (vacancy n 0) (vacancy n r) (poissonState n π rate)
      = variance (totalVac n) (poissonState n π rate) / (n : ℝ) := by
  set μ := poissonState n π rate with hμdef
  have hright : covariance (vacancy n 0) (totalVac n) μ
      = ∑ r : ZMod n, covariance (vacancy n 0) (vacancy n r) μ := by
    rw [totalVac_eq_sum]
    exact covariance_sum_right' (fun i _ => memLp_vacancy n π rate i) (memLp_vacancy n π rate 0)
  have hleft : variance (totalVac n) μ
      = ∑ r : ZMod n, covariance (vacancy n r) (totalVac n) μ := by
    rw [← covariance_self Measurable.of_discrete.aemeasurable, totalVac_eq_sum]
    exact covariance_sum_left' (fun i _ => memLp_vacancy n π rate i)
      (by rw [← totalVac_eq_sum]; exact memLp_totalVac n π rate)
  have hsum : ∑ r : ZMod n, covariance (vacancy n r) (totalVac n) μ
      = (n : ℝ) * covariance (vacancy n 0) (totalVac n) μ := by
    rw [Finset.sum_congr rfl (fun r _ => cov_vacancy_total_eq n π rate r)]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card n, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← hright, hleft, hsum, mul_div_cancel_left₀ _ hn]

lemma variance_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS : MemLp S 2 μ) (c : ℝ) :
    variance S μ ≤ ∫ ω, (S ω - c)^2 ∂μ := by
  set mS : ℝ := ∫ x, S x ∂μ with hmS
  have hS1 : Integrable S μ := hS.integrable one_le_two
  have hdiff : Integrable (fun ω => S ω - mS) μ :=
    hS1.sub (integrable_const _)
  have hsq : Integrable (fun ω => (S ω - mS)^2) μ := by
    simpa only [Pi.sub_apply, hmS] using (hS.sub (memLp_const mS)).integrable_sq
  have hadd1 : Integrable (fun ω => (S ω - mS)^2 + 2*(mS-c)*(S ω - mS)) μ :=
    hsq.add (hdiff.const_mul _)
  have hzero : ∫ ω, (S ω - mS) ∂μ = 0 := by
    rw [integral_sub hS1 (integrable_const _), integral_const, probReal_univ, one_smul,
      ← hmS, sub_self]
  have hexpand : (∫ ω, (S ω - c)^2 ∂μ)
      = (∫ ω, (S ω - mS)^2 ∂μ) + (mS - c)^2 := by
    have hpt : ∀ ω, (S ω - c)^2 = (S ω - mS)^2
        + 2*(mS-c)*(S ω - mS) + (mS-c)^2 := fun ω => by ring
    rw [integral_congr_ae (ae_of_all μ hpt),
      integral_add hadd1 (integrable_const _),
      integral_add hsq (hdiff.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hzero]
    ring
  rw [hexpand, variance_eq_integral hS.aemeasurable]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma sq_bound (n : ℕ) (lam : ℝ) (hlam : lam ≤ (n:ℝ)) (m : ℕ) :
    (((n:ℝ) - ((min m n : ℕ):ℝ)) - ((n:ℝ) - lam))^2 ≤ (((m:ℝ)) - lam)^2 := by
  rw [Nat.cast_min]
  by_cases hm : m ≤ n
  · have hcast : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hm
    rw [min_eq_left hcast]
    have heq : ((n:ℝ) - (m:ℝ)) - ((n:ℝ) - lam) = lam - (m:ℝ) := by ring
    rw [heq]
    have heq2 : (lam - (m:ℝ))^2 = (((m:ℝ)) - lam)^2 := by ring
    rw [heq2]
  · push Not at hm
    have hcast : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm.le
    rw [min_eq_right hcast]
    have h1 : (0:ℝ) ≤ (m:ℝ) - (n:ℝ) := by linarith
    have h2 : (0:ℝ) ≤ (m:ℝ) + (n:ℝ) - 2*lam := by linarith
    nlinarith [mul_nonneg h1 h2]

lemma poisson_hasSum_of_w {w : ℕ → ℝ} {lam : ℝ} (h0 : HasSum w 1)
    (h1 : ∀ n : ℕ, w (n+1) * ((n+1 : ℕ) : ℝ) = lam * w n)
    (h2 : ∀ n : ℕ, w (n+2) * (((n+2 : ℕ) : ℝ) * (((n+2 : ℕ) : ℝ) - 1)) = lam^2 * w n) :
    HasSum (fun m : ℕ => w m * (((m:ℝ) - lam))^2) lam := by
  have h1lam : HasSum (fun n => lam * w n) lam := by
    have h := h0.mul_left lam
    rwa [mul_one] at h
  have hshift1 : HasSum (fun n => w (n+1) * ((n+1 : ℕ) : ℝ)) lam :=
    h1lam.congr_fun (fun n => h1 n)
  have hsum1 : (∑ i ∈ Finset.range 1, w i * (i:ℝ)) = 0 := by simp
  have hE1 : HasSum (fun m => w m * (m:ℝ)) lam := by
    have h := (hasSum_nat_add_iff (f := fun m : ℕ => w m * (m:ℝ)) 1).mp hshift1
    rwa [hsum1, add_zero] at h
  have h2lam : HasSum (fun n => lam^2 * w n) (lam^2) := by
    have h := h0.mul_left (lam^2)
    rwa [mul_one] at h
  have hshift2 : HasSum (fun n => w (n+2) * (((n+2 : ℕ) : ℝ) * (((n+2 : ℕ) : ℝ) - 1))) (lam^2) :=
    h2lam.congr_fun (fun n => h2 n)
  have hsum2 : (∑ i ∈ Finset.range 2, w i * ((i:ℝ) * ((i:ℝ) - 1))) = 0 := by
    simp [Finset.sum_range_succ]
  have hE2 : HasSum (fun m => w m * ((m:ℝ) * ((m:ℝ) - 1))) (lam^2) := by
    have h := (hasSum_nat_add_iff (f := fun m : ℕ => w m * ((m:ℝ) * ((m:ℝ) - 1))) 2).mp hshift2
    rwa [hsum2, add_zero] at h
  have hcomb := ((hE2.add hE1).add ((h0.mul_left (lam^2)).add (hE1.mul_left (-2*lam))))
  have htarget : HasSum (fun m : ℕ => w m * (((m:ℝ) - lam))^2)
      ((lam^2 + lam) + (lam^2 * 1 + (-2*lam) * lam)) :=
    hcomb.congr_fun (fun m => by ring)
  rwa [show (lam^2 + lam) + (lam^2 * 1 + (-2*lam) * lam) = lam from by ring] at htarget

lemma poisson_hasSum_sq_sub (rate : ℝ≥0) :
    HasSum (fun m : ℕ => (Real.exp (-(rate:ℝ)) * (rate:ℝ)^m / (m.factorial:ℝ))
      * (((m:ℝ) - (rate:ℝ)))^2) (rate:ℝ) := by
  apply poisson_hasSum_of_w (hasSum_one_poissonMeasure rate)
  · intro n
    show (Real.exp (-(rate:ℝ)) * (rate:ℝ)^(n+1) / (((n+1).factorial : ℕ):ℝ)) * (((n+1:ℕ)):ℝ)
      = (rate:ℝ) * (Real.exp (-(rate:ℝ)) * (rate:ℝ)^n / (n.factorial:ℝ))
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  · intro n
    show (Real.exp (-(rate:ℝ)) * (rate:ℝ)^(n+2) / (((n+2).factorial : ℕ):ℝ))
        * ((((n+2:ℕ)):ℝ) * ((((n+2:ℕ)):ℝ) - 1))
      = (rate:ℝ)^2 * (Real.exp (-(rate:ℝ)) * (rate:ℝ)^n / (n.factorial:ℝ))
    have h2 : (n+2 : ℕ) = (n+1) + 1 := rfl
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    field_simp
    ring

lemma integral_occupiedPMF_sq (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (c : ℝ) (m : ℕ) :
    ∫ A, (totalVac n A - c)^2 ∂((occupiedPMF n m π).toMeasure)
      = (((n:ℝ) - ((min m n : ℕ):ℝ)) - c)^2 := by
  unfold occupiedPMF
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable]
  · have hconst : ∀ h : Fin m → ZMod n,
        (totalVac n (occupied n π (List.ofFn h)) - c)^2
          = (((n:ℝ) - ((min m n : ℕ):ℝ)) - c)^2 := by
      intro h
      unfold totalVac
      rw [occupied_card, List.length_ofFn]
    rw [integral_congr_ae (ae_of_all _ hconst), integral_const, probReal_univ, one_smul]
  · exact Measurable.of_discrete.aestronglyMeasurable

lemma integral_poissonState_sq (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (rate : ℝ≥0) (c : ℝ) :
    ∫ A, (totalVac n A - c)^2 ∂(poissonState n π rate)
      = ∑' m : ℕ, (Real.exp (-(rate:ℝ)) * (rate:ℝ)^m / (m.factorial:ℝ))
          * (((n:ℝ) - ((min m n : ℕ):ℝ)) - c)^2 := by
  have hInt : Integrable (fun A => (totalVac n A - c)^2) (poissonState n π rate) := by
    simpa only [Pi.sub_apply] using
      ((memLp_totalVac n π rate).sub (memLp_const c)).integrable_sq
  unfold poissonState
  rw [integral_sum_measure hInt]
  apply tsum_congr
  intro m
  rw [integral_smul_measure, integral_occupiedPMF_sq, smul_eq_mul]
  congr 1
  rw [← measureReal_def, poissonMeasure_real_singleton]

lemma variance_totalVac_le (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (rate : ℝ≥0)
    (hrate : (rate:ℝ) ≤ (n:ℝ)) :
    variance (totalVac n) (poissonState n π rate) ≤ (rate:ℝ) := by
  have hpoisson := poisson_hasSum_sq_sub rate
  have hw_nonneg : ∀ m : ℕ, 0 ≤ Real.exp (-(rate:ℝ)) * (rate:ℝ)^m / (m.factorial:ℝ) :=
    fun m => by positivity
  have hpoint : ∀ m : ℕ,
      (Real.exp (-(rate:ℝ)) * (rate:ℝ)^m / (m.factorial:ℝ))
        * (((n:ℝ) - ((min m n : ℕ):ℝ)) - ((n:ℝ) - (rate:ℝ)))^2
      ≤ (Real.exp (-(rate:ℝ)) * (rate:ℝ)^m / (m.factorial:ℝ))
        * (((m:ℝ)) - (rate:ℝ))^2 :=
    fun m => mul_le_mul_of_nonneg_left (sq_bound n (rate:ℝ) hrate m) (hw_nonneg m)
  have hSummR : Summable (fun m : ℕ => (Real.exp (-(rate:ℝ)) * (rate:ℝ)^m / (m.factorial:ℝ))
      * (((m:ℝ)) - (rate:ℝ))^2) := hpoisson.summable
  have hSummL : Summable (fun m : ℕ => (Real.exp (-(rate:ℝ)) * (rate:ℝ)^m / (m.factorial:ℝ))
      * (((n:ℝ) - ((min m n : ℕ):ℝ)) - ((n:ℝ) - (rate:ℝ)))^2) :=
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (hw_nonneg m) (sq_nonneg _)) hpoint hSummR
  calc variance (totalVac n) (poissonState n π rate)
      ≤ ∫ A, (totalVac n A - ((n:ℝ) - (rate:ℝ)))^2 ∂(poissonState n π rate) :=
        variance_le_integral_sub_sq (memLp_totalVac n π rate) _
    _ = ∑' m : ℕ, (Real.exp (-(rate:ℝ)) * (rate:ℝ)^m / (m.factorial:ℝ))
          * (((n:ℝ) - ((min m n : ℕ):ℝ)) - ((n:ℝ) - (rate:ℝ)))^2 :=
        integral_poissonState_sq n π rate _
    _ ≤ ∑' m : ℕ, (Real.exp (-(rate:ℝ)) * (rate:ℝ)^m / (m.factorial:ℝ))
          * (((m:ℝ)) - (rate:ℝ))^2 :=
        hSummL.tsum_le_tsum hpoint hSummR
    _ = (rate:ℝ) := hpoisson.tsum_eq

end QuadraticProbe717.Insertion

theorem solution (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∑ r : ZMod n, QuadraticProbe717.Insertion.vacancyCovariance n π
      (QuadraticProbe717.Insertion.poissonRate n ε) r ≤ 1 := by
  have hlam : ((QuadraticProbe717.Insertion.poissonRate n ε : ℝ≥0) : ℝ) = (1 - ε) * (n : ℝ) := by
    unfold QuadraticProbe717.Insertion.poissonRate
    rw [Real.coe_toNNReal _ (mul_nonneg (by linarith) (Nat.cast_nonneg n))]
  have hlam_nonneg : (0:ℝ) ≤ (1 - ε) * (n : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg n)
  have hle : ((QuadraticProbe717.Insertion.poissonRate n ε : ℝ≥0) : ℝ) ≤ (n : ℝ) := by
    rw [hlam]
    have hnn := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hdef : (∑ r : ZMod n, QuadraticProbe717.Insertion.vacancyCovariance n π
        (QuadraticProbe717.Insertion.poissonRate n ε) r)
      = ∑ r : ZMod n, covariance (QuadraticProbe717.Insertion.vacancy n 0)
          (QuadraticProbe717.Insertion.vacancy n r)
          (QuadraticProbe717.Insertion.poissonState n π
            (QuadraticProbe717.Insertion.poissonRate n ε)) :=
    Finset.sum_congr rfl (fun r _ => rfl)
  rw [hdef, QuadraticProbe717.Insertion.sum_cov_eq_var_div]
  calc ProbabilityTheory.variance (QuadraticProbe717.Insertion.totalVac n)
        (QuadraticProbe717.Insertion.poissonState n π
          (QuadraticProbe717.Insertion.poissonRate n ε)) / (n : ℝ)
      ≤ ((QuadraticProbe717.Insertion.poissonRate n ε : ℝ≥0) : ℝ) / (n : ℝ) := by
        have hv := QuadraticProbe717.Insertion.variance_totalVac_le n π
          (QuadraticProbe717.Insertion.poissonRate n ε) hle
        exact (div_le_div_iff_of_pos_right hnpos).mpr hv
    _ = 1 - ε := by
        rw [hlam]
        field_simp
    _ ≤ 1 := by linarith
