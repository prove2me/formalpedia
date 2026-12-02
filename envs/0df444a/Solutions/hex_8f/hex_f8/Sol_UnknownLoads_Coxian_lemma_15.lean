-- Prove2me | solution 1 for UnknownLoads.Coxian.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:38:54.860754+00:00
-- url     : https://prove2.me/submissions/2bd598a4-b587-4726-a859-8c19cc8439e6

import Mathlib
import Definitions.hex_ab.hex_93.Def_UnknownLoads_Coxian_Model
import Definitions.hex_fb.hex_3d.Def_UnknownLoads_Coxian_Construction
import Theorems.hex_9a.hex_a3.Thm_UnknownLoads_Coxian_poisson_fslln

-- ===== B_Basic =====

open MeasureTheory Filter Topology

namespace UnknownLoads.Coxian

lemma single_le_total {r : ℕ} (ν : Profile r) (m : Fin r) : ν m ≤ total ν := by
  unfold total
  exact Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

lemma mem_lowProfiles {r i : ℕ} {ν : Profile r} : ν ∈ lowProfiles r i ↔ total ν < i := by
  unfold lowProfiles
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun m => lt_of_le_of_lt (single_le_total ν m) h, h⟩

lemma lowProfiles_mono {r i j : ℕ} (hij : i ≤ j) : lowProfiles r i ⊆ lowProfiles r j := by
  intro ν hν
  rw [mem_lowProfiles] at hν ⊢
  omega

lemma qOf_le_one {r : ℕ} {s : Profile r → ℝ} (hs : ∀ ν, 0 ≤ s ν) (i : ℕ) : qOf s i ≤ 1 := by
  unfold qOf
  have : 0 ≤ ∑ ν ∈ lowProfiles r i, s ν := Finset.sum_nonneg (fun ν _ => hs ν)
  linarith

lemma qOf_antitone {r : ℕ} {s : Profile r → ℝ} (hs : ∀ ν, 0 ≤ s ν) {i j : ℕ} (hij : i ≤ j) :
    qOf s j ≤ qOf s i := by
  unfold qOf
  have := Finset.sum_le_sum_of_subset_of_nonneg (lowProfiles_mono (r := r) hij)
    (f := s) (fun ν _ _ => hs ν)
  linarith

lemma qOf_nonneg {r : ℕ} {s : Profile r → ℝ} (hs : InS s) (i : ℕ) : 0 ≤ qOf s i := by
  unfold qOf
  have := sum_le_hasSum (lowProfiles r i) (fun ν _ => (hs.1 ν).1) hs.2
  linarith

lemma qOf_zero {r : ℕ} (s : Profile r → ℝ) : qOf s 0 = 1 := by
  unfold qOf
  have : lowProfiles r 0 = ∅ := by
    ext ν; simp [mem_lowProfiles]
  simp [this]

/-- With finite support, `q(K+1) = 0`. -/
lemma qOf_eq_zero_of_support {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) {j : ℕ} (hj : K + 1 ≤ j) : qOf s j = 0 := by
  unfold qOf
  have : ∑ ν ∈ lowProfiles r j, s ν = 1 := by
    have h : HasSum s (∑ ν ∈ lowProfiles r j, s ν) :=
      hasSum_sum_of_ne_finset_zero (fun ν hν => by
      rw [mem_lowProfiles] at hν
      exact hK ν (by omega))
    exact h.unique hs.2
  linarith

lemma qOf_summable {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) : Summable (fun i : ℕ => qOf s (i + 1)) := by
  apply summable_of_ne_finset_zero (s := Finset.range K)
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  exact qOf_eq_zero_of_support hs hK (by omega)

lemma uMass_eq_sum {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) : uMass s = ∑ i ∈ Finset.range K, qOf s (i + 1) := by
  unfold uMass
  apply tsum_eq_sum
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  exact qOf_eq_zero_of_support hs hK (by omega)

lemma sum_qOf_le_uMass {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) (j : ℕ) :
    ∑ i ∈ Finset.range j, qOf s (i + 1) ≤ uMass s := by
  unfold uMass
  exact (qOf_summable hs hK).sum_le_tsum _ (fun i _ => qOf_nonneg hs _)

/-- `u ≥ h q(h)`. -/
lemma mul_qOf_le_uMass {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) (h : ℕ) : (h : ℝ) * qOf s h ≤ uMass s := by
  refine le_trans ?_ (sum_qOf_le_uMass hs hK h)
  have : ∀ i ∈ Finset.range h, qOf s h ≤ qOf s (i + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    exact qOf_antitone (fun ν => (hs.1 ν).1) (by omega)
  calc (h : ℝ) * qOf s h = ∑ i ∈ Finset.range h, qOf s h := by simp
    _ ≤ _ := Finset.sum_le_sum this

lemma floorDelta_le {Δ : ℕ} (hΔ : 1 ≤ Δ) (x : ℝ) : (floorDelta Δ x : ℝ) ≤ x := by
  unfold floorDelta
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  push_cast
  have := Int.floor_le (x / Δ)
  calc (Δ : ℝ) * ⌊x / Δ⌋ ≤ Δ * (x / Δ) := by gcongr
    _ = x := by field_simp

lemma lt_floorDelta_add {Δ : ℕ} (hΔ : 1 ≤ Δ) (x : ℝ) : x < (floorDelta Δ x : ℝ) + Δ := by
  unfold floorDelta
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  push_cast
  have := Int.lt_floor_add_one (x / Δ)
  calc x = Δ * (x / Δ) := by field_simp
    _ < Δ * (⌊x / Δ⌋ + 1) := by gcongr
    _ = Δ * ⌊x / Δ⌋ + Δ := by ring

end UnknownLoads.Coxian

-- ===== B_Reindex =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

lemma total_update {r : ℕ} (ν : Profile r) (m : Fin r) (k : ℕ) :
    total (Function.update ν m k) + ν m = total ν + k := by
  unfold total
  rw [Finset.sum_update_of_mem (Finset.mem_univ m)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have : Finset.univ \ {m} = Finset.univ.erase m := by
    ext x; simp
  rw [this]
  ring

lemma total_update_succ {r : ℕ} (ν : Profile r) (m : Fin r) :
    total (Function.update ν m (ν m + 1)) = total ν + 1 := by
  have := total_update ν m (ν m + 1); omega

lemma total_update_pred {r : ℕ} (ν : Profile r) (m : Fin r) (h : 0 < ν m) :
    total (Function.update ν m (ν m - 1)) + 1 = total ν := by
  have := total_update ν m (ν m - 1); omega

lemma total_update_swap {r : ℕ} (ν : Profile r) (m m' : Fin r) (hmm' : m ≠ m') (h : 0 < ν m') :
    total (Function.update (Function.update ν m (ν m + 1)) m' (ν m' - 1)) = total ν := by
  have h1 := total_update_succ ν m
  have h2 := total_update_pred (Function.update ν m (ν m + 1)) m'
    (by rw [Function.update_of_ne hmm'.symm]; exact h)
  rw [Function.update_of_ne hmm'.symm] at h2
  omega

/-- Reindexing for arrivals: `ν ↦ ν - e_{m}` maps `{ν ∈ low K : ν m > 0}` onto `low (K-1)`. -/
lemma sum_arrival_reindex {r : ℕ} (m : Fin r) (K : ℕ) (w F : Profile r → ℝ) :
    ∑ ν ∈ lowProfiles r K, w ν * (if 0 < ν m then F (Function.update ν m (ν m - 1)) else 0) =
      ∑ ν ∈ lowProfiles r (K - 1), w (Function.update ν m (ν m + 1)) * F ν := by
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun ν => Function.update ν m (ν m - 1))
    (fun ν => Function.update ν m (ν m + 1))
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    have := total_update_pred ν m hν.2
    omega
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    have := total_update_succ ν m
    refine ⟨by omega, by simp⟩
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    funext x
    by_cases hx : x = m
    · subst hx; simp; omega
    · simp [Function.update_of_ne hx]
  · intro ν _
    funext x
    by_cases hx : x = m
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    congr 1
    · congr 1
      funext x
      by_cases hx : x = m
      · subst hx; simp; omega
      · simp [Function.update_of_ne hx]

/-- Reindexing for departures: `ν ↦ ν + e_m` maps `low K` onto `{ν ∈ low (K+1) : ν m > 0}`. -/
lemma sum_departure_reindex {r : ℕ} (m : Fin r) (K : ℕ) (w F : Profile r → ℝ) :
    ∑ ν ∈ lowProfiles r K, w ν * F (Function.update ν m (ν m + 1)) =
      ∑ ν ∈ (lowProfiles r (K + 1)).filter (fun ν => 0 < ν m),
        w (Function.update ν m (ν m - 1)) * F ν := by
  symm
  apply Finset.sum_nbij' (fun ν => Function.update ν m (ν m - 1))
    (fun ν => Function.update ν m (ν m + 1))
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    have := total_update_pred ν m hν.2
    omega
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    have := total_update_succ ν m
    refine ⟨by omega, by simp⟩
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    funext x
    by_cases hx : x = m
    · subst hx; simp; omega
    · simp [Function.update_of_ne hx]
  · intro ν _
    funext x
    by_cases hx : x = m
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    congr 1
    congr 1
    funext x
    by_cases hx : x = m
    · subst hx; simp; omega
    · simp [Function.update_of_ne hx]

/-- Reindexing for phase transitions `m → m'`: `ν ↦ ν + e_m - e_{m'}` maps
`{ν ∈ low K : ν m' > 0}` onto `{ν ∈ low K : ν m > 0}`. -/
lemma sum_transition_reindex {r : ℕ} (m m' : Fin r) (hmm' : m ≠ m') (K : ℕ)
    (w F : Profile r → ℝ) :
    ∑ ν ∈ lowProfiles r K, w ν *
        (if 0 < ν m' then F (Function.update (Function.update ν m (ν m + 1)) m' (ν m' - 1))
          else 0) =
      ∑ ν ∈ (lowProfiles r K).filter (fun ν => 0 < ν m),
        w (Function.update (Function.update ν m' (ν m' + 1)) m (ν m - 1)) * F ν := by
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hm'm := hmm'.symm
  apply Finset.sum_nbij' (fun ν => Function.update (Function.update ν m (ν m + 1)) m' (ν m' - 1))
    (fun ν => Function.update (Function.update ν m' (ν m' + 1)) m (ν m - 1))
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    rw [total_update_swap ν m m' hmm' hν.2]
    refine ⟨hν.1, ?_⟩
    rw [Function.update_of_ne hmm', Function.update_self]; omega
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    rw [total_update_swap ν m' m hm'm hν.2]
    refine ⟨hν.1, ?_⟩
    rw [Function.update_of_ne hm'm, Function.update_self]; omega
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    funext x
    by_cases hx : x = m
    · subst hx; simp [Function.update_of_ne hmm']
    · by_cases hx' : x = m'
      · subst hx'; simp [Function.update_of_ne hm'm]; omega
      · simp [Function.update_of_ne hx, Function.update_of_ne hx']
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    funext x
    by_cases hx : x = m
    · subst hx; simp [Function.update_of_ne hmm']; omega
    · by_cases hx' : x = m'
      · subst hx'; simp [Function.update_of_ne hm'm]
      · simp [Function.update_of_ne hx, Function.update_of_ne hx']
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    congr 1
    congr 1
    funext x
    by_cases hx : x = m
    · subst hx; simp [Function.update_of_ne hmm']
    · by_cases hx' : x = m'
      · subst hx'; simp [Function.update_of_ne hm'm]; omega
      · simp [Function.update_of_ne hx, Function.update_of_ne hx']

end UnknownLoads.Coxian

-- ===== B_Path =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

/-! ### Left limits of càdlàg paths -/

lemma tendsto_leftLim_of_cadlag {f : ℝ → ℝ} (hf : IsCadlagOn f) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto f (𝓝[<] τ) (𝓝 (Function.leftLim f τ)) := by
  obtain ⟨L, hL⟩ := (hf τ hτ.le).2 hτ
  rwa [leftLim_eq_of_tendsto hL]

lemma nat_eq_of_abs_sub_lt_one {a b : ℕ} (h : |(a : ℝ) - b| < 1) : a = b := by
  rw [abs_lt] at h
  rcases lt_trichotomy a b with hab | hab | hab
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith [h.1]
  · exact hab
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab
    linarith [h.2]

/-- A càdlàg `ℕ`-valued path is constant, equal to its left limit, just before `τ > 0`. -/
lemma nat_cadlag_leftLim {ℓ : ℝ → ℕ} (hℓ : IsCadlagOn (fun t => (ℓ t : ℝ))) {τ : ℝ}
    (hτ : 0 < τ) : ∃ δ > 0, ∀ t ∈ Set.Ioo (τ - δ) τ, ℓ t = Function.leftLim ℓ τ := by
  obtain ⟨L, hL⟩ := (hℓ τ hτ.le).2 hτ
  have hev : ∀ᶠ t in 𝓝[<] τ, |(ℓ t : ℝ) - L| < 1 / 2 := by
    have := Metric.tendsto_nhds.mp hL (1 / 2) (by norm_num)
    simpa [Real.dist_eq] using this
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεP⟩ := hev
  set m := ℓ (τ - ε / 2) with hm
  have hconst : ∀ t ∈ Set.Ioo (τ - ε) τ, ℓ t = m := by
    intro t ht
    have h1 := hεP (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      ht.2
    have h2 := hεP (y := τ - ε / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (show τ - ε / 2 < τ by linarith)
    apply nat_eq_of_abs_sub_lt_one
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  refine ⟨ε, hε, fun t ht => ?_⟩
  rw [hconst t ht]
  symm
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT (show τ - ε < τ by linarith)] with x hx
  exact (hconst x hx).symm

/-! ### Integrality -/

/-- `x` is an integer. -/
def IsZ (x : ℝ) : Prop := ∃ z : ℤ, x = z

lemma IsZ.add {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩

lemma IsZ.sub {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; ring⟩

lemma IsZ.zero : IsZ 0 := ⟨0, by simp⟩

lemma IsZ.nat (k : ℕ) : IsZ (k : ℝ) := ⟨k, by simp⟩

lemma IsZ.sum {ι : Type*} (F : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ F, IsZ (f i)) :
    IsZ (∑ i ∈ F, f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using IsZ.zero
  | insert a F ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma IsZ.ite {p : Prop} [Decidable p] {x y : ℝ} (hx : IsZ x) (hy : IsZ y) :
    IsZ (if p then x else y) := by
  split_ifs <;> assumption

lemma IsZ.mul_sub_le {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : IsZ ((n : ℝ) * x)) (h : x < 1) :
    x ≤ 1 - 1 / n := by
  obtain ⟨z, hz⟩ := hx
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (z : ℝ) < n := by rw [← hz]; nlinarith
  have h2 : z + 1 ≤ (n : ℤ) := by exact_mod_cast h1
  have h3 : (z : ℝ) + 1 ≤ n := by exact_mod_cast h2
  rw [show 1 - 1 / (n : ℝ) = (n - 1) / n by field_simp, le_div_iff₀ hnpos]
  linarith

section Construction

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

lemma routeInd_mem (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ) :
    routeInd P u s ℓ i = 0 ∨ routeInd P u s ℓ i = 1 := by
  unfold routeInd
  split_ifs <;> simp

lemma routeInd_nonneg (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ) : 0 ≤ routeInd P u s ℓ i := by
  rcases routeInd_mem u s ℓ i with h | h <;> rw [h] <;> norm_num

lemma routeInd_le_one (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ) : routeInd P u s ℓ i ≤ 1 := by
  rcases routeInd_mem u s ℓ i with h | h <;> rw [h] <;> norm_num

lemma isZ_mul_arrivalsA (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (ℓ : ℝ → ℕ) (t : ℝ) (ν : Profile P.r) :
    IsZ ((n : ℝ) * arrivalsA prim n ω s ℓ t ν) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold arrivalsA
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
  apply IsZ.sum
  intro j _
  rcases routeInd_mem (P := P) (prim.U j ω) (leftLimState s (arrivalTime prim n ω j))
    (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν) with h | h
  · rw [h]; exact IsZ.zero
  · rw [h]; exact ⟨1, by simp⟩

lemma isZ_mul_transP (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) :
    IsZ ((n : ℝ) * transP prim n ω s t ν m) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold transP
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
  exact IsZ.nat _

lemma isZ_mul_depD (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) :
    IsZ ((n : ℝ) * depD prim n ω s t ν m) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold depD
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
  exact IsZ.nat _

/-- The occupancy states of the `n`-th system take values in `(1/n) ℤ`. -/
lemma solves_isZ (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k) {t : ℝ} (ht : 0 ≤ t) (ν : Profile P.r) :
    IsZ ((n : ℝ) * s t ν) := by
  rw [h.2.2.2.2.1 t ht ν]
  simp only [mul_add]
  refine ((IsZ.add ?_ ?_).add ?_).add ?_
  · obtain ⟨k, hk⟩ := hs0 ν; exact ⟨k, by rw [hk]; simp⟩
  · unfold arrivalsBar
    rw [mul_sub]
    refine IsZ.sub ?_ (isZ_mul_arrivalsA prim hn ω s ℓ t ν)
    rw [mul_ite, mul_zero]
    exact IsZ.ite (isZ_mul_arrivalsA prim hn ω s ℓ t _) IsZ.zero
  · unfold transBar
    rw [Finset.mul_sum]
    apply IsZ.sum
    intro m _
    split_ifs
    · rw [mul_sub]
      exact (isZ_mul_transP prim hn ω s t _ m).sub (isZ_mul_transP prim hn ω s t ν m)
    · rw [mul_sub, mul_zero]
      exact IsZ.zero.sub (isZ_mul_transP prim hn ω s t ν m)
    · simpa using IsZ.zero
  · unfold depBar
    rw [Finset.mul_sum]
    apply IsZ.sum
    intro m _
    rw [mul_sub]
    exact (isZ_mul_depD prim hn ω s t _ m).sub (isZ_mul_depD prim hn ω s t ν m)

lemma isZ_mul_qOf (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    IsZ ((n : ℝ) * qOf (s t) i) := by
  unfold qOf
  rw [mul_sub, mul_one, Finset.mul_sum]
  exact (IsZ.nat n).sub (IsZ.sum _ _ (fun ν _ => solves_isZ prim hn h hs0 ht ν))

/-! ### Arrival times -/

lemma arrivalTime_pos_le (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {t : ℝ}
    (ht : 0 ≤ t) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ arrivalCount prim n ω t) :
    0 < arrivalTime prim n ω k ∧ arrivalTime prim n ω k ≤ t := by
  set S : Set ℝ := {t' : ℝ | 0 ≤ t' ∧ k ≤ arrivalCount prim n ω t'} with hS
  have htS : t ∈ S := ⟨ht, hk⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hle : arrivalTime prim n ω k ≤ t := csInf_le hbdd htS
  refine ⟨?_, hle⟩
  -- right-continuity of the counting path at 0
  have hc := (prim.N (0, 0, 0)).rightContinuous ω 0 le_rfl
  have hpre : (fun x => (prim.N (0, 0, 0)).count x ω) ⁻¹' {(prim.N (0, 0, 0)).count 0 ω} ∈
      𝓝[≥] (0 : ℝ) :=
    hc (IsOpen.mem_nhds (isOpen_discrete _) rfl)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hpre
  have hzero : ∀ x ∈ Set.Ico (0 : ℝ) u, (prim.N (0, 0, 0)).count x ω = 0 := by
    intro x hx
    have := hsub hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
    rw [this, (prim.N (0, 0, 0)).zero]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases P.lam_nonneg.lt_or_eq with hlam | hlam
  · set c : ℝ := (n : ℝ) * P.lam with hc
    have hcpos : 0 < c := mul_pos hnpos hlam
    by_contra hcon
    push Not at hcon
    have hlt : sInf S < u / c := lt_of_le_of_lt hcon (div_pos hu hcpos)
    obtain ⟨x, hxS, hxu⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hlt
    have hcx : c * x ∈ Set.Ico (0 : ℝ) u := by
      refine ⟨mul_nonneg hcpos.le hxS.1, ?_⟩
      rw [lt_div_iff₀ hcpos] at hxu; linarith
    have h0 := hzero _ hcx
    have := hxS.2
    unfold arrivalCount at this
    rw [show (n : ℝ) * P.lam * x = c * x by rw [hc]] at this
    omega
  · exfalso
    unfold arrivalCount at hk
    rw [← hlam, mul_zero, zero_mul, (prim.N (0, 0, 0)).zero] at hk
    omega

/-! ### Routing -/

lemma partialMass_mono (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) :
    Monotone (partialMass P s) := by
  intro a b hab
  unfold partialMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => hs _)

lemma partialMassBelow_mono (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) (j : ℕ) :
    Monotone (partialMassBelow P s j) := by
  intro a b hab
  unfold partialMassBelow
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro k _ _
  split_ifs
  · exact hs _
  · exact le_rfl

lemma intervalI_unique (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) {u : ℝ} {i i' : ℕ}
    (h : u ∈ intervalI P s i) (h' : u ∈ intervalI P s i') : i = i' := by
  unfold intervalI at h h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := partialMass_mono s hs (show i + 1 ≤ i' by omega)
    linarith [h.2, h'.1]
  · have := partialMass_mono s hs (show i' + 1 ≤ i by omega)
    linarith [h.1, h'.2]

lemma intervalJ_unique (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) {j : ℕ} {u : ℝ} {i i' : ℕ}
    (h : u ∈ intervalJ P s j i) (h' : u ∈ intervalJ P s j i') : i = i' := by
  unfold intervalJ at h h'
  split_ifs at h h' with hq
  · have hc : 0 < 1 - qOf s j := by linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := partialMassBelow_mono s hs j (show i + 1 ≤ i' by omega)
      have := div_le_div_of_nonneg_right this hc.le
      linarith [h.2, h'.1]
    · have := partialMassBelow_mono s hs j (show i' + 1 ≤ i by omega)
      have := div_le_div_of_nonneg_right this hc.le
      linarith [h.1, h'.2]
  · simp at h

lemma intervalJ_empty_of_q_eq_one (s : Profile P.r → ℝ) {j i : ℕ} (hq : qOf s j = 1) :
    intervalJ P s j i = ∅ := by
  unfold intervalJ
  rw [if_neg (by rw [hq]; norm_num)]

lemma routeInd_eq_zero_of_high (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ)
    (hq : qOf s (ℓ + P.Δ) < 1) (hi : ℓ + P.Δ ≤ total (P.enum i)) : routeInd P u s ℓ i = 0 := by
  unfold routeInd
  rw [if_neg (by omega), if_neg (by omega), if_neg (by intro h; linarith [h.1])]

lemma routeInd_eq_one_iff (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ) :
    routeInd P u s ℓ i = 1 ↔
      (total (P.enum i) < ℓ ∧ u ∈ intervalJ P s ℓ i) ∨
      (ℓ ≤ total (P.enum i) ∧ total (P.enum i) < ℓ + P.Δ ∧ qOf s ℓ = 1 ∧
        u ∈ intervalJ P s (ℓ + P.Δ) i) ∨
      (ℓ + P.Δ ≤ total (P.enum i) ∧ qOf s (ℓ + P.Δ) = 1 ∧ u ∈ intervalI P s i) := by
  unfold routeInd
  split_ifs with a b c d e f <;> simp_all <;> omega

lemma routeInd_excl (u : ℝ) (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) (ℓ : ℕ) {i i' : ℕ}
    (hii' : i ≠ i') (h1 : routeInd P u s ℓ i = 1) : routeInd P u s ℓ i' = 0 := by
  have hqmono : qOf s (ℓ + P.Δ) = 1 → qOf s ℓ = 1 := by
    intro h
    have h1 := qOf_antitone hs (show ℓ ≤ ℓ + P.Δ by omega)
    have h2 := qOf_le_one hs ℓ
    linarith
  rcases routeInd_mem u s ℓ i' with h | h
  · exact h
  exfalso
  rw [routeInd_eq_one_iff] at h1 h
  have eJ : ∀ {j k : ℕ}, qOf s j = 1 → u ∈ intervalJ P s j k → False := by
    intro j k hq hu
    rw [intervalJ_empty_of_q_eq_one s hq] at hu
    exact hu
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ <;>
  rcases h with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3⟩
  · exact hii' (intervalJ_unique s hs a2 b2)
  · exact eJ b3 a2
  · exact eJ (hqmono b2) a2
  · exact eJ a3 b2
  · exact hii' (intervalJ_unique s hs a4 b4)
  · exact eJ b2 a4
  · exact eJ (hqmono a2) b2
  · exact eJ a2 b4
  · exact hii' (intervalI_unique s hs a3 b3)

lemma sum_routeInd_le_one (u : ℝ) (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) (ℓ : ℕ)
    (F : Finset ℕ) : ∑ i ∈ F, routeInd P u s ℓ i ≤ 1 := by
  by_cases h : ∃ i ∈ F, routeInd P u s ℓ i = 1
  · obtain ⟨i, hi, h1⟩ := h
    rw [Finset.sum_eq_single i (fun i' _ hne => routeInd_excl u s hs ℓ (Ne.symm hne) h1)
      (fun h => absurd hi h), h1]
  · push Not at h
    have : ∀ i ∈ F, routeInd P u s ℓ i = 0 := by
      intro i hi
      rcases routeInd_mem u s ℓ i with h' | h'
      · exact h'
      · exact absurd h' (h i hi)
    rw [Finset.sum_eq_zero this]; norm_num

end Construction

end UnknownLoads.Coxian

-- ===== B_Path2 =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

section Construction

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

lemma solves_nonneg {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {t : ℝ} (ht : 0 ≤ t)
    (ν : Profile P.r) : 0 ≤ s t ν := ((h.1 t ht).1 ν).1

lemma leftLimState_nonneg {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {τ : ℝ} (hτ : 0 < τ)
    (ν : Profile P.r) : 0 ≤ leftLimState s τ ν := by
  unfold leftLimState
  apply ge_of_tendsto (tendsto_leftLim_of_cadlag (h.2.2.1 ν) hτ)
  filter_upwards [Ioo_mem_nhdsLT hτ] with x hx
  exact solves_nonneg h hx.1.le ν

lemma tendsto_qOf_leftLim {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {τ : ℝ} (hτ : 0 < τ)
    (i : ℕ) : Tendsto (fun t => qOf (s t) i) (𝓝[<] τ) (𝓝 (qOf (leftLimState s τ) i)) := by
  unfold qOf
  apply Tendsto.sub tendsto_const_nhds
  apply tendsto_finsetSum
  intro ν _
  exact tendsto_leftLim_of_cadlag (h.2.2.1 ν) hτ

/-- Just before an arrival, at least one of the first `ℓ(τ⁻) + Δ` columns is not full:
`q(s(τ⁻), ℓ(τ⁻) + Δ) ≤ 1 - 1/n`. -/
lemma qOf_leftLim_le {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k) {τ : ℝ} (hτ : 0 < τ) :
    qOf (leftLimState s τ) (Function.leftLim ℓ τ + P.Δ) ≤ 1 - 1 / n := by
  obtain ⟨δ, hδ, hconst⟩ := nat_cadlag_leftLim h.2.2.2.1 hτ
  set L := Function.leftLim ℓ τ
  apply le_of_tendsto (tendsto_qOf_leftLim h hτ (L + P.Δ))
  filter_upwards [Ioo_mem_nhdsLT (show max (τ - δ) 0 < τ by
    apply max_lt <;> linarith)] with t ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht.1.le
  have hℓt : ℓ t = L := hconst t ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩
  have hfl := h.2.2.2.2.2 t ht0
  rw [hℓt] at hfl
  have hu : uMass (s t) < L + P.Δ := by
    have := lt_floorDelta_add P.Δ_pos (uMass (s t))
    rw [← hfl] at this
    exact_mod_cast this
  obtain ⟨K, hK⟩ := h.2.1 t ht0
  have hmul := mul_qOf_le_uMass (h.1 t ht0) hK (L + P.Δ)
  have hLpos : (0 : ℝ) < ((L + P.Δ : ℕ) : ℝ) := by
    have := P.Δ_pos; exact_mod_cast (show 0 < L + P.Δ by omega)
  have hq : qOf (s t) (L + P.Δ) < 1 := by
    by_contra hcon
    push Not at hcon
    have : ((L + P.Δ : ℕ) : ℝ) ≤ ((L + P.Δ : ℕ) : ℝ) * qOf (s t) (L + P.Δ) := by
      nlinarith
    push_cast at this hmul
    linarith
  exact IsZ.mul_sub_le hn (isZ_mul_qOf prim hn h hs0 ht0 _) hq

/-- The total arrivals to any finite family of profiles are at most `𝒩^λ_n(t)/n`. -/
lemma sum_arrivalsA_le {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {t : ℝ} (ht : 0 ≤ t)
    (G : Finset (Profile P.r)) :
    ∑ ν ∈ G, arrivalsA prim n ω s ℓ t ν ≤ (arrivalCount prim n ω t : ℝ) / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold arrivalsA
  rw [← Finset.mul_sum, Finset.sum_comm]
  rw [one_div, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hnpos.le)
  calc ∑ j ∈ Finset.Icc 1 (arrivalCount prim n ω t), ∑ ν ∈ G,
        routeInd P (prim.U j ω) (leftLimState s (arrivalTime prim n ω j))
          (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν)
      ≤ ∑ j ∈ Finset.Icc 1 (arrivalCount prim n ω t), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hτ := (arrivalTime_pos_le prim hn ω ht hj.1 hj.2).1
        rw [← Finset.sum_image (g := P.enum.symm) (fun x _ y _ hxy => P.enum.symm.injective hxy)]
        exact sum_routeInd_le_one _ _ (leftLimState_nonneg h hτ) _ _
    _ = (arrivalCount prim n ω t : ℝ) := by simp

/-- No arrivals to pools whose total exceeds every threshold `ℓ(τ⁻) + Δ` seen at arrivals. -/
lemma arrivalsA_eq_zero_of_high {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k) {t : ℝ} (ht : 0 ≤ t) (ν : Profile P.r)
    (hhigh : ∀ j, 1 ≤ j → j ≤ arrivalCount prim n ω t →
      Function.leftLim ℓ (arrivalTime prim n ω j) + P.Δ ≤ total ν) :
    arrivalsA prim n ω s ℓ t ν = 0 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold arrivalsA
  rw [Finset.sum_eq_zero, mul_zero]
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hτ := (arrivalTime_pos_le prim hn ω ht hj.1 hj.2).1
  apply routeInd_eq_zero_of_high
  · have := qOf_leftLim_le hn h hs0 hτ
    have : (0 : ℝ) < 1 / n := by positivity
    linarith
  · simpa using hhigh j hj.1 hj.2

lemma transP_eq_zero_of_zero (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) (hν : ν m = 0) :
    transP prim n ω s t ν m = 0 := by
  unfold transP
  simp [hν, (prim.N _).zero]

lemma depD_eq_zero_of_zero (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) (hν : ν m = 0) :
    depD prim n ω s t ν m = 0 := by
  unfold depD
  simp [hν, (prim.N _).zero]

lemma depD_nonneg (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) :
    0 ≤ depD prim n ω s t ν m := by
  unfold depD
  positivity

lemma transP_nonneg (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) :
    0 ≤ transP prim n ω s t ν m := by
  unfold transP
  positivity

lemma arrivalsA_nonneg (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (ℓ : ℝ → ℕ) (t : ℝ) (ν : Profile P.r) :
    0 ≤ arrivalsA prim n ω s ℓ t ν := by
  unfold arrivalsA
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun j _ => routeInd_nonneg _ _ _ _)

/-- Weighted sums of the arrival term `Ā_n` over `low K`. -/
lemma sum_arrivalsBar (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (ℓ : ℝ → ℕ) (t : ℝ) (K : ℕ) (w : Profile P.r → ℝ) :
    ∑ ν ∈ lowProfiles P.r K, w ν * arrivalsBar prim n ω s ℓ t ν =
      ∑ ν ∈ lowProfiles P.r (K - 1),
          w (Function.update ν (firstPhase P) (ν (firstPhase P) + 1)) *
            arrivalsA prim n ω s ℓ t ν -
        ∑ ν ∈ lowProfiles P.r K, w ν * arrivalsA prim n ω s ℓ t ν := by
  unfold arrivalsBar
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [sum_arrival_reindex]

/-- Weighted sums of the departure term `D̄_n` over `low K`. -/
lemma sum_depBar (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (K : ℕ) (w : Profile P.r → ℝ) :
    ∑ ν ∈ lowProfiles P.r K, w ν * depBar prim n ω s t ν =
      ∑ m : Fin P.r, (∑ ν ∈ (lowProfiles P.r (K + 1)).filter (fun ν => 0 < ν m),
          w (Function.update ν m (ν m - 1)) * depD prim n ω s t ν m -
        ∑ ν ∈ lowProfiles P.r K, w ν * depD prim n ω s t ν m) := by
  unfold depBar
  simp_rw [Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_sub_distrib]
  rw [sum_departure_reindex m K w (fun ν => depD prim n ω s t ν m)]

/-- Weighted sums of the transition term `P̄_n` over `low K`. -/
lemma sum_transBar (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (K : ℕ) (w : Profile P.r → ℝ) :
    ∑ ν ∈ lowProfiles P.r K, w ν * transBar prim n ω s t ν =
      ∑ m : Fin P.r, if hm : m.val + 1 < P.r then
        (∑ ν ∈ (lowProfiles P.r K).filter (fun ν => 0 < ν m),
          w (Function.update (Function.update ν ⟨m.val + 1, hm⟩ (ν ⟨m.val + 1, hm⟩ + 1)) m
            (ν m - 1)) * transP prim n ω s t ν m -
          ∑ ν ∈ lowProfiles P.r K, w ν * transP prim n ω s t ν m) else 0 := by
  unfold transBar
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m.val + 1 < P.r
  · simp only [dif_pos hm, mul_sub, Finset.sum_sub_distrib]
    have hne : m ≠ ⟨m.val + 1, hm⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [sum_transition_reindex m ⟨m.val + 1, hm⟩ hne K w (fun ν => transP prim n ω s t ν m)]
  · simp [dif_neg hm]

/-- Column balance: `q(t, j+1) ≤ q(0, j+1) + (arrivals to level `j` pools)`. -/
lemma qOf_le_column_balance {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {t : ℝ} (ht : 0 ≤ t)
    (j : ℕ) :
    qOf (s t) (j + 1) ≤ qOf (prim.s0 n ω) (j + 1) +
      (∑ ν ∈ lowProfiles P.r (j + 1), arrivalsA prim n ω s ℓ t ν -
        ∑ ν ∈ lowProfiles P.r j, arrivalsA prim n ω s ℓ t ν) := by
  have heq : ∑ ν ∈ lowProfiles P.r (j + 1), s t ν =
      ∑ ν ∈ lowProfiles P.r (j + 1), prim.s0 n ω ν +
      ∑ ν ∈ lowProfiles P.r (j + 1), (1 : ℝ) * arrivalsBar prim n ω s ℓ t ν +
      ∑ ν ∈ lowProfiles P.r (j + 1), (1 : ℝ) * transBar prim n ω s t ν +
      ∑ ν ∈ lowProfiles P.r (j + 1), (1 : ℝ) * depBar prim n ω s t ν := by
    simp only [one_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ν _
    exact h.2.2.2.2.1 t ht ν
  rw [sum_arrivalsBar, sum_transBar, sum_depBar] at heq
  simp only [one_mul, Nat.add_sub_cancel] at heq
  have htr : ∀ m : Fin P.r, (if hm : m.val + 1 < P.r then
        (∑ ν ∈ (lowProfiles P.r (j + 1)).filter (fun ν => 0 < ν m), transP prim n ω s t ν m -
          ∑ ν ∈ lowProfiles P.r (j + 1), transP prim n ω s t ν m) else 0) = 0 := by
    intro m
    split_ifs
    · rw [Finset.sum_filter_of_ne (fun ν _ hne => ?_), sub_self]
      by_contra hpos
      push Not at hpos
      exact hne (transP_eq_zero_of_zero prim n ω s t ν m (by omega))
    · rfl
  simp only [htr, Finset.sum_const_zero, add_zero] at heq
  have hdep : ∀ m : Fin P.r, 0 ≤ ∑ ν ∈ (lowProfiles P.r (j + 1 + 1)).filter (fun ν => 0 < ν m),
      depD prim n ω s t ν m - ∑ ν ∈ lowProfiles P.r (j + 1), depD prim n ω s t ν m := by
    intro m
    rw [sub_nonneg]
    calc ∑ ν ∈ lowProfiles P.r (j + 1), depD prim n ω s t ν m
        = ∑ ν ∈ (lowProfiles P.r (j + 1)).filter (fun ν => 0 < ν m), depD prim n ω s t ν m := by
          rw [Finset.sum_filter_of_ne (fun ν _ hne => ?_)]
          by_contra hpos
          push Not at hpos
          exact hne (depD_eq_zero_of_zero prim n ω s t ν m (by omega))
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.filter_subset_filter _ (lowProfiles_mono (by omega))
          · intro ν _ _; exact depD_nonneg prim n ω s t ν m
  have hdep' := Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) => hdep m)
  unfold qOf
  linarith

end Construction

end UnknownLoads.Coxian

-- ===== B_L15 =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

lemma eq_zero_of_qOf_eq_zero {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hq : qOf s K = 0) (ν : Profile r) (hν : K ≤ total ν) : s ν = 0 := by
  have hnot : ν ∉ lowProfiles r K := by rw [mem_lowProfiles]; omega
  have h1 := sum_le_hasSum (insert ν (lowProfiles r K)) (fun μ _ => (hs.1 μ).1) hs.2
  rw [Finset.sum_insert hnot] at h1
  unfold qOf at hq
  have := (hs.1 ν).1
  linarith

lemma uMass_le_of_qOf_eq_zero {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {B : ℕ}
    (hq : qOf s (B + 1) = 0) : uMass s ≤ B := by
  have hK : ∀ ν, B < total ν → s ν = 0 := fun ν hν => eq_zero_of_qOf_eq_zero hs hq ν hν
  rw [uMass_eq_sum hs hK]
  calc ∑ i ∈ Finset.range B, qOf s (i + 1) ≤ ∑ i ∈ Finset.range B, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => qOf_le_one (fun ν => (hs.1 ν).1) _)
    _ = B := by simp

section Construction

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

/-- Pathwise mass bound: `u_n(t) ≤ B + 𝒩^λ_n(t)/n`. -/
lemma uMass_le_arrivals {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0S : InS (prim.s0 n ω)) {B : ℕ} (hB : qOf (prim.s0 n ω) (B + 1) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    uMass (s t) ≤ B + (arrivalCount prim n ω t : ℝ) / n := by
  obtain ⟨K, hK⟩ := h.2.1 t ht
  rw [uMass_eq_sum (h.1 t ht) hK]
  set S : ℕ → ℝ := fun k => ∑ ν ∈ lowProfiles P.r k, arrivalsA prim n ω s ℓ t ν
  have h1 : ∑ i ∈ Finset.range K, qOf (s t) (i + 1) ≤
      ∑ i ∈ Finset.range K, (qOf (prim.s0 n ω) (i + 1) + (S (i + 1) - S i)) :=
    Finset.sum_le_sum (fun i _ => qOf_le_column_balance h ht i)
  rw [Finset.sum_add_distrib, Finset.sum_range_sub] at h1
  have hS0 : S 0 = 0 := by
    simp only [S]
    have : lowProfiles P.r 0 = ∅ := by ext ν; simp [mem_lowProfiles]
    simp [this]
  have hSK : S K ≤ (arrivalCount prim n ω t : ℝ) / n := sum_arrivalsA_le hn h ht _
  have hs0K : ∀ ν, B < total ν → prim.s0 n ω ν = 0 :=
    fun ν hν => eq_zero_of_qOf_eq_zero hs0S hB ν hν
  have hq0 := sum_qOf_le_uMass hs0S hs0K K
  have hu0 := uMass_le_of_qOf_eq_zero hs0S hB
  linarith

lemma leftLim_le_of_le {ℓ : ℝ → ℕ} (hℓ : IsCadlagOn (fun t => (ℓ t : ℝ))) {τ t : ℝ}
    (hτ : 0 < τ) (hτt : τ ≤ t) {L : ℕ} (hL : ∀ x ∈ Set.Icc (0 : ℝ) t, ℓ x ≤ L) :
    Function.leftLim ℓ τ ≤ L := by
  obtain ⟨δ, hδ, hconst⟩ := nat_cadlag_leftLim hℓ hτ
  set x := max (τ - δ / 2) (τ / 2)
  have hx : x ∈ Set.Ioo (τ - δ) τ := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
    max_lt (by linarith) (by linarith)⟩
  rw [← hconst x hx]
  apply hL
  exact ⟨le_trans (by linarith) (le_max_right _ _), le_trans hx.2.le hτt⟩

/-- Pathwise column bound: no pools beyond column `L + Δ` if thresholds stay `≤ L`. -/
lemma qOf_eq_zero_of_threshold_le {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k)
    (hs0S : InS (prim.s0 n ω)) {B : ℕ} (hB : qOf (prim.s0 n ω) (B + 1) = 0)
    {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : ∀ x ∈ Set.Icc (0 : ℝ) t, ℓ x ≤ L) (hBL : B ≤ L + P.Δ) :
    qOf (s t) (L + P.Δ + 1) = 0 := by
  have hbal := qOf_le_column_balance h ht (L + P.Δ)
  have hq0 : qOf (prim.s0 n ω) (L + P.Δ + 1) = 0 := by
    have := qOf_antitone (fun ν => (hs0S.1 ν).1) (show B + 1 ≤ L + P.Δ + 1 by omega)
    have := qOf_nonneg hs0S (L + P.Δ + 1)
    linarith
  have hA : ∑ ν ∈ lowProfiles P.r (L + P.Δ + 1), arrivalsA prim n ω s ℓ t ν =
      ∑ ν ∈ lowProfiles P.r (L + P.Δ), arrivalsA prim n ω s ℓ t ν := by
    rw [← Finset.sum_sdiff (lowProfiles_mono (r := P.r) (show L + P.Δ ≤ L + P.Δ + 1 by omega))]
    rw [Finset.sum_eq_zero, zero_add]
    intro ν hν
    rw [Finset.mem_sdiff, mem_lowProfiles, mem_lowProfiles] at hν
    apply arrivalsA_eq_zero_of_high hn h hs0 ht ν
    intro j hj1 hj2
    have hτ := arrivalTime_pos_le prim hn ω ht hj1 hj2
    have := leftLim_le_of_le h.2.2.2.1 hτ.1 hτ.2 hL
    omega
  rw [hA, sub_self, add_zero, hq0] at hbal
  exact le_antisymm hbal (qOf_nonneg (h.1 t ht) _)

end Construction

end UnknownLoads.Coxian

-- ===== B_L15main =====

open MeasureTheory Filter Topology

namespace UnknownLoads.Coxian

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

lemma arrivalCount_mono (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω) {t t' : ℝ} (ht : 0 ≤ t)
    (htt' : t ≤ t') : arrivalCount prim n ω t ≤ arrivalCount prim n ω t' := by
  unfold arrivalCount
  apply (prim.N (0, 0, 0)).mono ω
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg) ht
  · exact mul_le_mul_of_nonneg_left htt' (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg)

theorem lemma15_main (sys : System P Ω μP) (T : ℝ) (hT : 0 < T) :
    ∃ BT : ℕ, 0 < BT ∧ ∀ᵐ ω ∂μP, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      sys.q n ω t (BT + 1) = 0 ∧ sys.ℓ n ω t ≤ BT := by
  set L : ℕ := sys.B + ⌈P.lam * T⌉₊ + 1 with hLdef
  refine ⟨L + P.Δ, by have := P.Δ_pos; omega, ?_⟩
  filter_upwards [sys.solves, sys.s0_good, poisson_fslln (sys.N (0, 0, 0))] with ω hsol hgood hfs
  have hconv := (hfs (P.lam * T)).tendsto_at (show P.lam * T ∈ Set.Icc 0 (P.lam * T) from
    ⟨mul_nonneg P.lam_nonneg hT.le, le_rfl⟩)
  have hev : ∀ᶠ n : ℕ in atTop,
      ((sys.N (0, 0, 0)).count ((n : ℝ) * (P.lam * T)) ω : ℝ) / n < P.lam * T + 1 :=
    hconv.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1 t ht
  have h := hsol n hn1
  obtain ⟨hs0S, hs0int, hB⟩ := hgood n hn1
  have hNT : (arrivalCount sys.toPrimitives n ω T : ℝ) / n < P.lam * T + 1 := by
    unfold arrivalCount; rw [mul_assoc]; exact hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hceil : P.lam * T ≤ ⌈P.lam * T⌉₊ := Nat.le_ceil _
  -- threshold bound on [0, T]
  have hℓ : ∀ x ∈ Set.Icc (0 : ℝ) T, sys.ℓ n ω x ≤ L := by
    intro x hx
    have hu := uMass_le_arrivals hn1 h hs0S hB hx.1
    have hmono : (arrivalCount sys.toPrimitives n ω x : ℝ) / n ≤
        (arrivalCount sys.toPrimitives n ω T : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ hnpos.le
      exact_mod_cast arrivalCount_mono sys.toPrimitives n ω hx.1 hx.2
    have hfl := h.2.2.2.2.2 x hx.1
    have hle := floorDelta_le P.Δ_pos (uMass (sys.s n ω x))
    rw [← hfl] at hle
    have : ((sys.ℓ n ω x : ℤ) : ℝ) < (L : ℝ) + 1 := by
      push_cast at hle ⊢
      rw [hLdef]; push_cast
      linarith
    have : (sys.ℓ n ω x : ℝ) < (L : ℝ) + 1 := by exact_mod_cast this
    have : sys.ℓ n ω x < L + 1 := by exact_mod_cast this
    omega
  refine ⟨?_, le_trans (hℓ t ht) (by omega)⟩
  show qOf (sys.s n ω t) (L + P.Δ + 1) = 0
  exact qOf_eq_zero_of_threshold_le hn1 h hs0int hs0S hB ht.1
    (fun x hx => hℓ x ⟨hx.1, hx.2.trans ht.2⟩) (by omega)

end UnknownLoads.Coxian


open MeasureTheory Filter Topology
open UnknownLoads.Coxian

theorem solution {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (sys : System P Ω μP) (T : ℝ) (hT : 0 < T) :
    ∃ BT : ℕ, 0 < BT ∧ ∀ᵐ ω ∂μP, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      sys.q n ω t (BT + 1) = 0 ∧ sys.ℓ n ω t ≤ BT :=
  lemma15_main sys T hT
