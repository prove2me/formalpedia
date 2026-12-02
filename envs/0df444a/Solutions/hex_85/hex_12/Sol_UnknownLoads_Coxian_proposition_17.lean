-- Prove2me | solution 1 for UnknownLoads.Coxian.proposition_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:37:19.818163+00:00
-- url     : https://prove2.me/submissions/c34df0d8-7fcb-464e-b1fb-68db9b0d2903

import Mathlib
import Definitions.hex_ab.hex_93.Def_UnknownLoads_Coxian_Model
import Definitions.hex_fb.hex_3d.Def_UnknownLoads_Coxian_Construction
import Definitions.hex_bf.hex_6e.Def_UnknownLoads_Coxian_NicePaths
import Theorems.hex_e4.hex_0a.Thm_UnknownLoads_Coxian_relCompactLipLimits_of_asymp_lipschitz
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

-- ===== C_Meas =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

/-- A function right-continuous at every point is measurable (dyadic approximation from the
right). -/
lemma measurable_of_rightContinuous {f : ℝ → ℝ} (hf : ∀ t, ContinuousWithinAt f (Set.Ici t) t) :
    Measurable f := by
  let g : ℕ → ℝ → ℝ := fun k t => f ((⌈t * 2 ^ k⌉ : ℤ) / 2 ^ k)
  have hg : ∀ k, Measurable (g k) := by
    intro k
    have h1 : Measurable (fun t : ℝ => ⌈t * 2 ^ k⌉) :=
      Int.measurable_ceil.comp (measurable_id.mul_const _)
    have h2 : Measurable (fun j : ℤ => f ((j : ℝ) / 2 ^ k)) := measurable_from_top
    exact h2.comp h1
  apply measurable_of_tendsto_metrizable hg
  rw [tendsto_pi_nhds]
  intro t
  have hpt : Tendsto (fun k : ℕ => ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k) atTop (𝓝[≥] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hb : ∀ k : ℕ, |((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k - t| ≤ 1 / 2 ^ k := by
        intro k
        have hpos : (0 : ℝ) < 2 ^ k := by positivity
        have h1 := Int.le_ceil (t * 2 ^ k)
        have h2 := Int.ceil_lt_add_one (t * 2 ^ k)
        have e1 : t ≤ ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k := by rw [le_div_iff₀ hpos]; exact h1
        have e2 : ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k ≤ t + 1 / 2 ^ k := by
          rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']; linarith
        rw [abs_le]; constructor <;> linarith
      have h0 : Tendsto (fun k : ℕ => 1 / (2 : ℝ) ^ k) atTop (𝓝 0) := by
        have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        convert this using 1
        funext k; simp [one_div, inv_pow]
      have := squeeze_zero (fun k => abs_nonneg _) hb h0
      exact (tendsto_iff_dist_tendsto_zero).mpr (by simpa [Real.dist_eq] using this)
    · filter_upwards with k
      show t ≤ ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k
      rw [le_div_iff₀ (by positivity)]
      exact Int.le_ceil _
  exact (hf t).tendsto.comp hpt

/-- A càdlàg path on `[0, ∞)`, extended constantly to the left of `0`, is measurable. -/
lemma measurable_cadlag_ext {f : ℝ → ℝ} (hf : IsCadlagOn f) :
    Measurable (fun t => f (max t 0)) := by
  apply measurable_of_rightContinuous
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · apply ContinuousAt.continuousWithinAt
    refine (continuousAt_const (y := f 0)).congr ?_
    filter_upwards [Iio_mem_nhds ht] with x hx
    simp [max_eq_right (Set.mem_Iio.mp hx).le]
  · have h1 : ContinuousWithinAt (fun x : ℝ => max x 0) (Set.Ici t) t :=
      (continuous_id.max continuous_const).continuousWithinAt
    have h2 : Set.MapsTo (fun x : ℝ => max x 0) (Set.Ici t) (Set.Ici t) := by
      intro x hx
      simp only [Set.mem_Ici] at hx ⊢
      exact le_trans hx (le_max_left _ _)
    have h3 := ContinuousWithinAt.comp (g := f) (by
      rw [show max t 0 = t from max_eq_left ht]; exact (hf t ht).1) h1 h2
    exact h3

/-- A bounded càdlàg path is interval integrable on `[0, t]`. -/
lemma intervalIntegrable_cadlag {f : ℝ → ℝ} (hf : IsCadlagOn f) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → |f t| ≤ M) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b := by
  have hmeas := measurable_cadlag_ext hf
  have heq : Set.EqOn f (fun t => f (max t 0)) (Set.uIcc a b) := by
    intro t ht
    have : 0 ≤ t := le_trans (le_min ha hb) ht.1
    simp [max_eq_left this]
  rw [intervalIntegrable_iff']
  refine ⟨?_, HasFiniteIntegral.restrict_of_bounded (C := M) ?_ ?_⟩
  · exact ((hmeas.aestronglyMeasurable (μ := volume.restrict (Set.uIcc a b))).congr
      ((ae_restrict_mem measurableSet_uIcc).mono (fun t ht => (heq ht).symm)))
  · simp [Real.volume_Icc]
  · filter_upwards [ae_restrict_mem measurableSet_uIcc] with t ht
    have : 0 ≤ t := le_trans (le_min ha hb) ht.1
    simpa [Real.norm_eq_abs] using hM t this

end UnknownLoads.Coxian

-- ===== E_Lip =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

/-- Eventually `(L, ε)`-Lipschitz on `[0, T]` for every `ε > 0`. -/
def EvLip (G : ℕ → ℝ → ℝ) (T L : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
    |G n t - G n t'| ≤ L * |t - t'| + ε

lemma EvLip.add {G H : ℕ → ℝ → ℝ} {T L L' : ℝ} (hG : EvLip G T L) (hH : EvLip H T L') :
    EvLip (fun n t => G n t + H n t) T (L + L') := by
  intro ε hε
  filter_upwards [hG (ε / 2) (by positivity), hH (ε / 2) (by positivity)] with n h1 h2 t ht t' ht'
  have a := h1 t ht t' ht'
  have b := h2 t ht t' ht'
  calc |G n t + H n t - (G n t' + H n t')| ≤ |G n t - G n t'| + |H n t - H n t'| := by
        rw [show G n t + H n t - (G n t' + H n t') = (G n t - G n t') + (H n t - H n t') by ring]
        exact abs_add_le _ _
    _ ≤ (L + L') * |t - t'| + ε := by linarith

lemma EvLip.neg {G : ℕ → ℝ → ℝ} {T L : ℝ} (hG : EvLip G T L) :
    EvLip (fun n t => -G n t) T L := by
  intro ε hε
  filter_upwards [hG ε hε] with n h t ht t' ht'
  rw [show -G n t - -G n t' = -(G n t - G n t') by ring, abs_neg]
  exact h t ht t' ht'

lemma EvLip.sub {G H : ℕ → ℝ → ℝ} {T L L' : ℝ} (hG : EvLip G T L) (hH : EvLip H T L') :
    EvLip (fun n t => G n t - H n t) T (L + L') := by
  have := hG.add hH.neg
  simpa [sub_eq_add_neg] using this

lemma EvLip.const (c : ℝ) {T : ℝ} : EvLip (fun _ _ => c) T 0 := by
  intro ε hε
  filter_upwards with n t _ t' _
  simp; linarith

lemma EvLip.mono {G : ℕ → ℝ → ℝ} {T L L' : ℝ} (hG : EvLip G T L) (hLL' : L ≤ L') :
    EvLip G T L' := by
  intro ε hε
  filter_upwards [hG ε hε] with n h t ht t' ht'
  have := h t ht t' ht'
  have : L * |t - t'| ≤ L' * |t - t'| := mul_le_mul_of_nonneg_right hLL' (abs_nonneg _)
  linarith

lemma EvLip.congr {G H : ℕ → ℝ → ℝ} {T L : ℝ} (hG : EvLip G T L)
    (h : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, G n t = H n t) : EvLip H T L := by
  intro ε hε
  filter_upwards [hG ε hε, h] with n h1 h2 t ht t' ht'
  rw [← h2 t ht, ← h2 t' ht']
  exact h1 t ht t' ht'

lemma EvLip.sum {ι : Type*} (F : Finset ι) {G : ι → ℕ → ℝ → ℝ} {T : ℝ} {L : ι → ℝ}
    (hG : ∀ i ∈ F, EvLip (G i) T (L i)) :
    EvLip (fun n t => ∑ i ∈ F, G i n t) T (∑ i ∈ F, L i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using EvLip.const 0 (T := T)
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hG a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hG i (Finset.mem_insert_of_mem hi)))

lemma EvLip.ite {p : Prop} [Decidable p] {G H : ℕ → ℝ → ℝ} {T L L' : ℝ} (hG : EvLip G T L)
    (hH : EvLip H T L') (hL : 0 ≤ L) (hL' : 0 ≤ L') :
    EvLip (fun n t => if p then G n t else H n t) T (L + L') := by
  by_cases h : p
  · simpa [h] using hG.mono (by linarith)
  · simpa [h] using hH.mono (by linarith)

lemma EvLip.dite {p : Prop} [Decidable p] {G : p → ℕ → ℝ → ℝ} {T L : ℝ}
    (hG : ∀ hp : p, EvLip (G hp) T L) (hL : 0 ≤ L) :
    EvLip (fun n t => if hp : p then G hp n t else 0) T L := by
  by_cases h : p
  · simpa [h] using hG h
  · simpa [h] using (EvLip.const 0 (T := T)).mono hL

/-- Composition with a uniformly near-identity map: if `g_n → id` uniformly on `[0, X]` and the
inner paths `a_n` are `c`-Lipschitz with values in `[0, X]`, then `g_n ∘ a_n` is eventually
`(c, ε)`-Lipschitz. -/
lemma evLip_comp_near_id {g : ℕ → ℝ → ℝ} {a : ℕ → ℝ → ℝ} {T X c : ℝ}
    (hg : TendstoUniformlyOn g (fun x => x) atTop (Set.Icc 0 X))
    (ha : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, a n t ∈ Set.Icc 0 X)
    (hlip : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      |a n t - a n t'| ≤ c * |t - t'|) :
    EvLip (fun n t => g n (a n t)) T c := by
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hg
  filter_upwards [hg (ε / 2) (by positivity), ha, hlip] with n h1 h2 h3 t ht t' ht'
  have e1 := h1 (a n t) (h2 t ht)
  have e2 := h1 (a n t') (h2 t' ht')
  rw [Real.dist_eq] at e1 e2
  have e3 := h3 t ht t' ht'
  rw [abs_lt] at e1 e2
  rw [abs_le] at e3 ⊢
  constructor <;> linarith [e3.1, e3.2, e1.1, e1.2, e2.1, e2.2]

/-- Integral of a `[0,1]`-valued càdlàg path times `c ≥ 0`: values in `[0, c t]` and
`c`-Lipschitz. -/
lemma integral_cadlag_bounds {f : ℝ → ℝ} (hf : IsCadlagOn f) (hf01 : ∀ t, 0 ≤ t → 0 ≤ f t ∧ f t ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    0 ≤ ∫ τ in (0 : ℝ)..t, c * f τ ∧ ∫ τ in (0 : ℝ)..t, c * f τ ≤ c * t ∧
      |(∫ τ in (0 : ℝ)..t, c * f τ) - ∫ τ in (0 : ℝ)..t', c * f τ| ≤ c * |t - t'| := by
  have hM : ∀ x, 0 ≤ x → |f x| ≤ 1 := fun x hx => by
    rw [abs_le]; constructor <;> linarith [(hf01 x hx).1, (hf01 x hx).2]
  have hint : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun τ => c * f τ) volume a b :=
    fun a b ha hb => (intervalIntegrable_cadlag hf hM a b ha hb).const_mul c
  refine ⟨?_, ?_, ?_⟩
  · apply intervalIntegral.integral_nonneg ht
    intro u hu
    exact mul_nonneg hc (hf01 u hu.1).1
  · have : ∫ τ in (0 : ℝ)..t, c * f τ ≤ ∫ τ in (0 : ℝ)..t, c := by
      apply intervalIntegral.integral_mono_on ht (hint 0 t le_rfl ht) (by simp)
      intro u hu
      have := (hf01 u hu.1).2
      nlinarith
    simpa [mul_comm] using this
  · have key := intervalIntegral.integral_interval_sub_left (hint 0 t le_rfl ht) (hint 0 t' le_rfl ht')
    have key' : (∫ τ in (0 : ℝ)..t, c * f τ) - ∫ τ in (0 : ℝ)..t', c * f τ =
        ∫ τ in t'..t, c * f τ := key
    rw [key']
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t') (b := t)
      (f := fun τ => c * f τ) (C := c) (by
        intro x hx
        have hx0 : 0 ≤ x := by
          rcases Set.mem_uIoc.mp hx with h | h
          · linarith [h.1]
          · linarith [h.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
        have := hM x hx0
        nlinarith [abs_nonneg (f x)])
    rwa [Real.norm_eq_abs] at this

/-- Shifting a sequence by one preserves relative compactness with Lipschitz limits. -/
lemma relCompactLipLimits_of_succ {X : Type*} {F : ℕ → ℝ → X → ℝ} {T : ℝ}
    (h : RelCompactLipLimits (fun n => F (n + 1)) T) : RelCompactLipLimits F T := by
  have key : ∀ φ : ℕ → ℕ, StrictMono φ →
      StrictMono (fun k => φ (k + 1) - 1) ∧ ∀ k, φ (k + 1) - 1 + 1 = φ (k + 1) := by
    intro φ hφ
    have hφ1 : ∀ k, 1 ≤ φ (k + 1) := fun k => Nat.le_trans (Nat.le_add_left 1 k) (hφ.id_le (k + 1))
    refine ⟨fun a b hab => ?_, fun k => by have := hφ1 k; omega⟩
    have h1 := hφ (show a + 1 < b + 1 by omega)
    have h2 := hφ1 a
    show φ (a + 1) - 1 < φ (b + 1) - 1
    omega
  constructor
  · intro φ hφ
    obtain ⟨hφ', e⟩ := key φ hφ
    obtain ⟨ψ, hψ, g, hg⟩ := h.1 _ hφ'
    refine ⟨fun k => ψ k + 1, fun a b hab => by simpa using hψ hab, g, ?_⟩
    intro x
    have := hg x
    simp only [e] at this
    exact this
  · intro φ hφ g hg x
    obtain ⟨hφ', e⟩ := key φ hφ
    apply h.2 _ hφ' g _ x
    intro y
    have h1 := hg y
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (h1 ε hε)] with k hk
    simp only [e]
    exact hk

end UnknownLoads.Coxian

-- ===== E_P14 =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

lemma EvLip.shift {G : ℕ → ℝ → ℝ} {T L : ℝ} (hG : EvLip G T L) :
    EvLip (fun n t => G (n + 1) t) T L := by
  intro ε hε
  exact (tendsto_add_atTop_nat 1).eventually (hG ε hε)

lemma EvLip.const' (c : ℕ → ℝ) {T : ℝ} : EvLip (fun n _ => c n) T 0 := by
  intro ε hε
  filter_upwards with n t _ t' _
  simp; linarith

lemma sum_Icc_sub_le {r : ℕ → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) {N1 N2 : ℕ}
    (h : N1 ≤ N2) :
    0 ≤ ∑ j ∈ Finset.Icc 1 N2, r j - ∑ j ∈ Finset.Icc 1 N1, r j ∧
      ∑ j ∈ Finset.Icc 1 N2, r j - ∑ j ∈ Finset.Icc 1 N1, r j ≤ (N2 : ℝ) - N1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : ∑ j ∈ Finset.Icc 1 (N1 + (d + 1)), r j =
        ∑ j ∈ Finset.Icc 1 (N1 + d), r j + r (N1 + d + 1) := by
      rw [show N1 + (d + 1) = N1 + d + 1 by ring]
      exact Finset.sum_Icc_succ_top (by omega) _
    rw [hs]
    have := ih (by omega)
    have h0 := hr0 (N1 + d + 1)
    have h1 := hr1 (N1 + d + 1)
    push_cast at this ⊢
    constructor <;> linarith [this.1, this.2]

section Sys

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

lemma arrivalsA_diff (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω) (s : ℝ → Profile P.r → ℝ)
    (ℓ : ℝ → ℕ) (ν : Profile P.r) {t t' : ℝ} (ht : 0 ≤ t') (htt' : t' ≤ t) :
    |arrivalsA prim n ω s ℓ t ν - arrivalsA prim n ω s ℓ t' ν| ≤
      |(arrivalCount prim n ω t : ℝ) / n - (arrivalCount prim n ω t' : ℝ) / n| := by
  have hmono : arrivalCount prim n ω t' ≤ arrivalCount prim n ω t := by
    unfold arrivalCount
    apply (prim.N (0, 0, 0)).mono ω
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg) ht
    · exact mul_le_mul_of_nonneg_left htt' (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg)
  set rr : ℕ → ℝ := fun j => routeInd P (prim.U j ω) (leftLimState s (arrivalTime prim n ω j))
    (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν)
  have key := sum_Icc_sub_le (r := rr) (fun j => routeInd_nonneg _ _ _ _)
    (fun j => routeInd_le_one _ _ _ _) hmono
  unfold arrivalsA
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : ((arrivalCount prim n ω t' : ℕ) : ℝ) ≤ (arrivalCount prim n ω t : ℕ) := by
    exact_mod_cast hmono
  rw [show ∀ S S' : ℝ, 1 / (n : ℝ) * S - 1 / (n : ℝ) * S' = (S - S') / n from
      fun S S' => by ring,
    show (arrivalCount prim n ω t : ℝ) / n - (arrivalCount prim n ω t' : ℝ) / n =
      ((arrivalCount prim n ω t : ℝ) - arrivalCount prim n ω t') / n by ring]
  rw [abs_of_nonneg (div_nonneg key.1 hnn), abs_of_nonneg (div_nonneg (by linarith) hnn)]
  exact div_le_div_of_nonneg_right key.2 hnn

lemma arrivalsA_le (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω) (s : ℝ → Profile P.r → ℝ)
    (ℓ : ℝ → ℕ) (ν : Profile P.r) (t : ℝ) :
    arrivalsA prim n ω s ℓ t ν ≤ (arrivalCount prim n ω t : ℝ) / n := by
  have := sum_Icc_sub_le (r := fun j => routeInd P (prim.U j ω)
    (leftLimState s (arrivalTime prim n ω j))
    (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν))
    (fun j => routeInd_nonneg _ _ _ _) (fun j => routeInd_le_one _ _ _ _)
    (Nat.zero_le (arrivalCount prim n ω t))
  rw [Finset.Icc_eq_empty_of_lt (show 0 < 1 by norm_num), Finset.sum_empty, sub_zero,
    Nat.cast_zero, sub_zero] at this
  unfold arrivalsA
  rw [one_div_mul_eq_div]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  exact div_le_div_of_nonneg_right this.2 (Nat.cast_nonneg _)

/-- The arrival processes are eventually `(λ, ε)`-Lipschitz on `[0, T]`. -/
lemma evLip_arrivals (sys : System P Ω μP) (ω : Ω) {T : ℝ}
    (hb : TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => (arrivalCount sys.toPrimitives n ω t : ℝ) / n)
      (fun t => P.lam * t) atTop (Set.Icc 0 T)) (ν : Profile P.r) :
    EvLip (fun n t => sys.A n ω t ν) T P.lam := by
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hb
  filter_upwards [hb (ε / 2) (by positivity)] with n hn
  have key : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T, t' ≤ t →
      |sys.A n ω t ν - sys.A n ω t' ν| ≤ P.lam * |t - t'| + ε := by
    intro t ht t' ht' htt'
    have h1 := arrivalsA_diff sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω) ν ht'.1 htt'
    have e1 := hn t ht
    have e2 := hn t' ht'
    rw [Real.dist_eq, abs_lt] at e1 e2
    have : |(arrivalCount sys.toPrimitives n ω t : ℝ) / n -
        (arrivalCount sys.toPrimitives n ω t' : ℝ) / n| ≤ P.lam * |t - t'| + ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr htt'), abs_le]
      constructor <;> nlinarith [P.lam_nonneg]
    exact le_trans h1 this
  intro t ht t' ht'
  rcases le_total t' t with h | h
  · exact key t ht t' ht' h
  · rw [abs_sub_comm, abs_sub_comm t t']; exact key t' ht' t ht h

lemma evLip_count_comp {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω μP) (ω : Ω) {X T c : ℝ}
    (hN : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => (N.count ((n : ℝ) * x) ω : ℝ) / n)
      (fun x => x) atTop (Set.Icc 0 X))
    (a : ℕ → ℝ → ℝ)
    (ha : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, a n t ∈ Set.Icc 0 X)
    (hlip : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      |a n t - a n t'| ≤ c * |t - t'|) :
    EvLip (fun n t => (1 / (n : ℝ)) * (N.count ((n : ℝ) * a n t) ω : ℝ)) T c := by
  have := evLip_comp_near_id hN ha hlip
  refine this.congr (Eventually.of_forall fun n t _ => ?_)
  show (N.count ((n : ℝ) * a n t) ω : ℝ) / n = 1 / (n : ℝ) * (N.count ((n : ℝ) * a n t) ω : ℝ)
  rw [one_div_mul_eq_div]

lemma p_nonneg (P : Params) (m : Fin P.r) : 0 ≤ P.p m := by
  by_cases h : m.val + 1 = P.r
  · rw [P.p_last m h]
  · exact (P.p_mem m h).1.le

lemma p_le_one (P : Params) (m : Fin P.r) : P.p m ≤ 1 := by
  by_cases h : m.val + 1 = P.r
  · rw [P.p_last m h]; norm_num
  · exact (P.p_mem m h).2.le

/-- Integral inner clocks of `𝒫_n` and `𝒟_n` with rate factor `c ∈ [0, μ_m ν(m)]`. -/
lemma clock_bounds (sys : System P Ω μP) {ω : Ω}
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (ν : Profile P.r) (m : Fin P.r) {T q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T,
      (∫ τ in (0 : ℝ)..t, q * P.μ m * (ν m : ℝ) * sys.s n ω τ ν) ∈
        Set.Icc 0 (P.μ m * (ν m : ℝ) * T)) ∧
    (∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      |(∫ τ in (0 : ℝ)..t, q * P.μ m * (ν m : ℝ) * sys.s n ω τ ν) -
        ∫ τ in (0 : ℝ)..t', q * P.μ m * (ν m : ℝ) * sys.s n ω τ ν| ≤
        q * P.μ m * (ν m : ℝ) * |t - t'|) := by
  have hc : 0 ≤ q * P.μ m * (ν m : ℝ) :=
    mul_nonneg (mul_nonneg hq0 (P.μ_pos m).le) (Nat.cast_nonneg _)
  have hμν : 0 ≤ P.μ m * (ν m : ℝ) := mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg _)
  constructor
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have h := hsol n hn
    have hb := integral_cadlag_bounds (h.2.2.1 ν) (fun x hx => ((h.1 x hx).1 ν)) hc ht.1 ht.1
    refine ⟨hb.1, le_trans hb.2.1 ?_⟩
    calc q * P.μ m * (ν m : ℝ) * t = q * (P.μ m * (ν m : ℝ) * t) := by ring
      _ ≤ 1 * (P.μ m * (ν m : ℝ) * T) := by
          apply mul_le_mul hq1 (mul_le_mul_of_nonneg_left ht.2 hμν)
            (mul_nonneg hμν ht.1) zero_le_one
      _ = _ := by ring
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht t' ht'
    have h := hsol n hn
    exact (integral_cadlag_bounds (h.2.2.1 ν) (fun x hx => ((h.1 x hx).1 ν)) hc ht.1 ht'.1).2.2

lemma evLip_trans (sys : System P Ω μP) {ω : Ω} {T : ℝ}
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (hc : ∀ (ν : Profile P.r) (i : Fin P.r) (j : Fin 2),
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ((sys.N (ν, i.succ, j)).count ((n : ℝ) * t) ω : ℝ) / n)
        (fun t => t) atTop (Set.Icc 0 (P.μ i * (ν i : ℝ) * T)))
    (ν : Profile P.r) (m : Fin P.r) :
    EvLip (fun n t => sys.Ptr n ω t ν m) T (P.p m * P.μ m * (ν m : ℝ)) := by
  obtain ⟨h1, h2⟩ := clock_bounds sys hsol ν m (T := T) (p_nonneg P m) (p_le_one P m)
  exact evLip_count_comp (sys.N (ν, m.succ, 0)) ω (hc ν m 0) _ h1 h2

lemma evLip_dep (sys : System P Ω μP) {ω : Ω} {T : ℝ}
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (hc : ∀ (ν : Profile P.r) (i : Fin P.r) (j : Fin 2),
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ((sys.N (ν, i.succ, j)).count ((n : ℝ) * t) ω : ℝ) / n)
        (fun t => t) atTop (Set.Icc 0 (P.μ i * (ν i : ℝ) * T)))
    (ν : Profile P.r) (m : Fin P.r) :
    EvLip (fun n t => sys.D n ω t ν m) T ((1 - P.p m) * P.μ m * (ν m : ℝ)) := by
  obtain ⟨h1, h2⟩ := clock_bounds sys hsol ν m (T := T) (sub_nonneg.mpr (p_le_one P m))
    (by linarith [p_nonneg P m])
  exact evLip_count_comp (sys.N (ν, m.succ, 1)) ω (hc ν m 1) _ h1 h2

/-- Bound for `(1/n) 𝒩(n a)` with `0 ≤ a ≤ X`, uniformly in `n`. -/
lemma count_comp_bdd {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω μP) (ω : Ω) {X : ℝ} (hX : 0 ≤ X)
    (hN : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => (N.count ((n : ℝ) * x) ω : ℝ) / n)
      (fun x => x) atTop (Set.Icc 0 X)) :
    ∃ M : ℝ, ∀ n : ℕ, ∀ a ∈ Set.Icc 0 X, |(1 / (n : ℝ)) * (N.count ((n : ℝ) * a) ω : ℝ)| ≤ M := by
  have hconv := hN.tendsto_at (show X ∈ Set.Icc 0 X from ⟨hX, le_rfl⟩)
  obtain ⟨M, hM⟩ := hconv.bddAbove_range
  refine ⟨M, fun n a ha => ?_⟩
  rw [abs_of_nonneg (by positivity), one_div_mul_eq_div]
  have hmono : N.count ((n : ℝ) * a) ω ≤ N.count ((n : ℝ) * X) ω :=
    N.mono ω (mul_nonneg (Nat.cast_nonneg _) ha.1) (mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _))
  have : ((N.count ((n : ℝ) * a) ω : ℕ) : ℝ) ≤ (N.count ((n : ℝ) * X) ω : ℕ) := by
    exact_mod_cast hmono
  have h2 := hM ⟨n, rfl⟩
  calc (N.count ((n : ℝ) * a) ω : ℝ) / n ≤ (N.count ((n : ℝ) * X) ω : ℝ) / n :=
        div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
    _ ≤ M := h2

/-- Pathwise Proposition 14. -/
theorem prop14_pathwise (sys : System P Ω μP) {ω : Ω} {T : ℝ} (hT : 0 ≤ T)
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (hb : TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => (arrivalCount sys.toPrimitives n ω t : ℝ) / n)
      (fun t => P.lam * t) atTop (Set.Icc 0 T))
    (hc : ∀ (ν : Profile P.r) (i : Fin P.r) (j : Fin 2),
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ((sys.N (ν, i.succ, j)).count ((n : ℝ) * t) ω : ℝ) / n)
        (fun t => t) atTop (Set.Icc 0 (P.μ i * (ν i : ℝ) * T))) :
    Prop14Property sys T ω := by
  have hμν : ∀ (m : Fin P.r) (ν : Profile P.r), 0 ≤ P.μ m * (ν m : ℝ) * T := fun m ν =>
    mul_nonneg (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg _)) hT
  have hA : ∀ ν, EvLip (fun n t => sys.A n ω t ν) T P.lam := evLip_arrivals sys ω hb
  have hPt : ∀ ν m, EvLip (fun n t => sys.Ptr n ω t ν m) T (P.p m * P.μ m * (ν m : ℝ)) :=
    evLip_trans sys hsol hc
  have hD : ∀ ν m, EvLip (fun n t => sys.D n ω t ν m) T ((1 - P.p m) * P.μ m * (ν m : ℝ)) :=
    evLip_dep sys hsol hc
  have hLP : ∀ (ν : Profile P.r) m, 0 ≤ P.p m * P.μ m * (ν m : ℝ) := fun ν m =>
    mul_nonneg (mul_nonneg (p_nonneg P m) (P.μ_pos m).le) (Nat.cast_nonneg _)
  have hLD : ∀ (ν : Profile P.r) m, 0 ≤ (1 - P.p m) * P.μ m * (ν m : ℝ) := fun ν m =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (p_le_one P m)) (P.μ_pos m).le) (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply relCompactLipLimits_of_asymp_lipschitz
    · intro ν
      obtain ⟨M, hM⟩ := (hb.tendsto_at (show T ∈ Set.Icc 0 T from ⟨hT, le_rfl⟩)).bddAbove_range
      refine ⟨M, fun n t ht => ?_⟩
      have h0 := arrivalsA_nonneg sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω) t ν
      have h1 := arrivalsA_le sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω) ν t
      have h2 : (arrivalCount sys.toPrimitives n ω t : ℝ) / n ≤
          (arrivalCount sys.toPrimitives n ω T : ℝ) / n := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have : arrivalCount sys.toPrimitives n ω t ≤ arrivalCount sys.toPrimitives n ω T := by
          unfold arrivalCount
          apply (sys.N (0, 0, 0)).mono ω
          · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg) ht.1
          · exact mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg)
        exact_mod_cast this
      have h3 := hM ⟨n, rfl⟩
      show |arrivalsA sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω) t ν| ≤ M
      rw [abs_of_nonneg h0]
      exact le_trans h1 (le_trans h2 h3)
    · intro ν
      exact ⟨P.lam, P.lam_nonneg, hA ν⟩
  · intro m
    apply relCompactLipLimits_of_asymp_lipschitz
    · intro ν
      obtain ⟨M, hM⟩ := count_comp_bdd (sys.N (ν, m.succ, 0)) ω (hμν m ν) (hc ν m 0)
      refine ⟨M, fun n t ht => ?_⟩
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have := hM 0 0 ⟨le_rfl, hμν m ν⟩
        simp only [CharP.cast_eq_zero, div_zero, zero_mul, abs_zero] at this ⊢
        show |transP sys.toPrimitives 0 ω (sys.s 0 ω) t ν m| ≤ M
        simp [transP]; simpa using this
      obtain ⟨h1, -⟩ := clock_bounds sys hsol ν m (T := T) (p_nonneg P m) (p_le_one P m)
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp h1
      have h := hsol n hn
      have hb' := integral_cadlag_bounds (h.2.2.1 ν) (fun x hx => ((h.1 x hx).1 ν))
        (hLP ν m) ht.1 ht.1
      apply hM n
      refine ⟨hb'.1, le_trans hb'.2.1 ?_⟩
      have := mul_le_mul (p_le_one P m) (mul_le_mul_of_nonneg_left ht.2
        (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg (ν m))))
        (mul_nonneg (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg (ν m))) ht.1) zero_le_one
      nlinarith
    · intro ν
      exact ⟨_, hLP ν m, hPt ν m⟩
  · intro m
    apply relCompactLipLimits_of_asymp_lipschitz
    · intro ν
      obtain ⟨M, hM⟩ := count_comp_bdd (sys.N (ν, m.succ, 1)) ω (hμν m ν) (hc ν m 1)
      refine ⟨M, fun n t ht => ?_⟩
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have := hM 0 0 ⟨le_rfl, hμν m ν⟩
        show |depD sys.toPrimitives 0 ω (sys.s 0 ω) t ν m| ≤ M
        simp [depD]; simpa using this
      have h := hsol n hn
      have hb' := integral_cadlag_bounds (h.2.2.1 ν) (fun x hx => ((h.1 x hx).1 ν))
        (hLD ν m) ht.1 ht.1
      apply hM n
      refine ⟨hb'.1, le_trans hb'.2.1 ?_⟩
      have hp := p_nonneg P m
      have := mul_le_mul (show 1 - P.p m ≤ 1 by linarith) (mul_le_mul_of_nonneg_left ht.2
        (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg (ν m))))
        (mul_nonneg (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg (ν m))) ht.1) zero_le_one
      nlinarith
    · intro ν
      exact ⟨_, hLD ν m, hD ν m⟩
  · apply relCompactLipLimits_of_succ
    apply relCompactLipLimits_of_asymp_lipschitz
    · intro ν
      refine ⟨1, fun n t ht => ?_⟩
      have h := ((hsol (n + 1) (by omega)).1 t ht.1).1 ν
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    · intro ν
      -- s_n(ν) = s_n(0, ν) + Ā + P̄ + D̄
      have hAbar : EvLip (fun n t => arrivalsBar sys.toPrimitives n ω (sys.s n ω)
          (sys.ℓ n ω) t ν) T (P.lam + 0 + P.lam) := by
        unfold arrivalsBar
        exact (EvLip.ite (hA _) (EvLip.const 0) P.lam_nonneg le_rfl).sub (hA ν)
      have hPbar : EvLip (fun n t => transBar sys.toPrimitives n ω (sys.s n ω) t ν) T
          (∑ m : Fin P.r, (P.p m * P.μ m * ((ν m : ℝ) + 1) + 0 + P.p m * P.μ m * (ν m : ℝ))) := by
        unfold transBar
        apply EvLip.sum Finset.univ
        intro m _
        have hL0 : 0 ≤ P.p m * P.μ m * ((ν m : ℝ) + 1) + 0 + P.p m * P.μ m * (ν m : ℝ) := by
          have := hLP ν m
          have : 0 ≤ P.p m * P.μ m * ((ν m : ℝ) + 1) :=
            mul_nonneg (mul_nonneg (p_nonneg P m) (P.μ_pos m).le) (by positivity)
          linarith
        apply EvLip.dite _ hL0
        intro hm
        have hne : m ≠ ⟨m.val + 1, hm⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        set ν'' := Function.update (Function.update ν m (ν m + 1)) ⟨m.val + 1, hm⟩
          (ν ⟨m.val + 1, hm⟩ - 1)
        have hν'' : ν'' m = ν m + 1 := by
          simp only [ν'']
          rw [Function.update_of_ne hne, Function.update_self]
        have h1 := (EvLip.ite (p := 0 < ν ⟨m.val + 1, hm⟩) (hPt ν'' m) (EvLip.const 0) (hLP _ m)
          le_rfl).sub (hPt ν m)
        rw [hν''] at h1
        push_cast at h1
        exact h1
      have hDbar : EvLip (fun n t => depBar sys.toPrimitives n ω (sys.s n ω) t ν) T
          (∑ m : Fin P.r, ((1 - P.p m) * P.μ m * ((Function.update ν m (ν m + 1) m : ℕ) : ℝ) +
            (1 - P.p m) * P.μ m * (ν m : ℝ))) := by
        unfold depBar
        apply EvLip.sum Finset.univ
        intro m _
        exact (hD _ m).sub (hD ν m)
      have hsum := (((EvLip.const' (fun n => sys.s0 n ω ν) (T := T)).add hAbar).add hPbar).add
        hDbar
      have hs := hsum.congr (by
        filter_upwards [eventually_ge_atTop 1] with n hn t ht
        exact ((hsol n hn).2.2.2.2.1 t ht.1 ν).symm)
      exact ⟨_, le_max_right _ 0, (hs.mono (le_max_left _ 0)).shift⟩

end Sys

end UnknownLoads.Coxian

namespace UnknownLoads.Coxian

theorem prop14_main {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (sys : System P Ω μP) (T : ℝ) (hT : 0 < T) :
    ∀ᵐ ω ∂μP, Prop14Property sys T ω := by
  have harr := poisson_fslln (sys.N (0, 0, 0))
  have hall : ∀ᵐ ω ∂μP, ∀ x : Profile P.r × Fin P.r × Fin 2, ∀ T' : ℝ,
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) =>
        ((sys.N (x.1, x.2.1.succ, x.2.2)).count ((n : ℝ) * t) ω : ℝ) / n) (fun t => t) atTop
        (Set.Icc 0 T') := by
    rw [ae_all_iff]
    intro x
    exact poisson_fslln (sys.N (x.1, x.2.1.succ, x.2.2))
  filter_upwards [sys.solves, harr, hall] with ω h0 harrω hallω
  apply prop14_pathwise sys hT.le h0
  · have h := harrω (P.lam * T)
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with n hn t ht
    have ht' : P.lam * t ∈ Set.Icc 0 (P.lam * T) :=
      ⟨mul_nonneg P.lam_nonneg ht.1, mul_le_mul_of_nonneg_left ht.2 P.lam_nonneg⟩
    have := hn (P.lam * t) ht'
    simpa [arrivalCount, mul_assoc] using this
  · intro ν i j
    exact hallω (ν, i, j) _

end UnknownLoads.Coxian

-- ===== F_P18a =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

/-! ### Pathwise facts for Proposition 18 -/

/-- `n (s(t, ν) - s_n(0, ν)) ∈ ℤ`. -/
lemma isZ_mul_sub_s0 (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {t : ℝ} (ht : 0 ≤ t)
    (ν : Profile P.r) : IsZ ((n : ℝ) * (s t ν - prim.s0 n ω ν)) := by
  rw [h.2.2.2.2.1 t ht ν]
  rw [show prim.s0 n ω ν + arrivalsBar prim n ω s ℓ t ν + transBar prim n ω s t ν +
      depBar prim n ω s t ν - prim.s0 n ω ν = arrivalsBar prim n ω s ℓ t ν +
      transBar prim n ω s t ν + depBar prim n ω s t ν by ring]
  simp only [mul_add]
  refine (IsZ.add ?_ ?_).add ?_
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

lemma IsZ.eq_zero_of_abs_lt_one {x : ℝ} (hx : IsZ x) (h : |x| < 1) : x = 0 := by
  obtain ⟨z, rfl⟩ := hx
  have : |z| < 1 := by exact_mod_cast h
  have := Int.abs_lt_one_iff.mp this
  simp [this]

lemma isZ_mul_qOf_sub (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {t : ℝ} (ht : 0 ≤ t)
    (i : ℕ) : IsZ ((n : ℝ) * (qOf (s t) i - qOf (prim.s0 n ω) i)) := by
  unfold qOf
  rw [show (1 - ∑ ν ∈ lowProfiles P.r i, s t ν) - (1 - ∑ ν ∈ lowProfiles P.r i, prim.s0 n ω ν) =
      0 - ∑ ν ∈ lowProfiles P.r i, (s t ν - prim.s0 n ω ν) by rw [Finset.sum_sub_distrib]; ring]
  rw [mul_sub, mul_zero, Finset.mul_sum]
  exact IsZ.zero.sub (IsZ.sum _ _ (fun ν _ => isZ_mul_sub_s0 prim hn h ht ν))

/-- At a left limit, `q(s(τ⁻), ℓ(τ⁻) + Δ) < 1` (no integrality of the initial state needed:
`n q_n` moves on a shifted lattice). -/
lemma qOf_leftLim_lt_one {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {τ : ℝ} (hτ : 0 < τ) :
    qOf (leftLimState s τ) (Function.leftLim ℓ τ + P.Δ) < 1 := by
  obtain ⟨δ, hδ, hconst⟩ := nat_cadlag_leftLim h.2.2.2.1 hτ
  set L := Function.leftLim ℓ τ
  set Q := qOf (leftLimState s τ) (L + P.Δ)
  have hlim := tendsto_qOf_leftLim h hτ (L + P.Δ)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ∀ᶠ t in 𝓝[<] τ, 0 ≤ t ∧ qOf (s t) (L + P.Δ) < 1 := by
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
    refine ⟨ht0, ?_⟩
    by_contra hcon
    push Not at hcon
    have : ((L + P.Δ : ℕ) : ℝ) ≤ ((L + P.Δ : ℕ) : ℝ) * qOf (s t) (L + P.Δ) := by
      nlinarith
    push_cast at this hmul
    linarith
  by_contra hQ
  push Not at hQ
  have hclose : ∀ᶠ t in 𝓝[<] τ, |qOf (s t) (L + P.Δ) - Q| < 1 / (2 * n) := by
    have := Metric.tendsto_nhds.mp hlim (1 / (2 * n)) (by positivity)
    simpa [Real.dist_eq] using this
  have hev := hlt.and hclose
  obtain ⟨t1, ht1⟩ := hev.exists
  have hc : ∀ᶠ t in 𝓝[<] τ, qOf (s t) (L + P.Δ) = qOf (s t1) (L + P.Δ) := by
    filter_upwards [hev] with t ht
    have hz := (isZ_mul_qOf_sub prim hn h ht.1.1 (L + P.Δ)).sub
      (isZ_mul_qOf_sub prim hn h ht1.1.1 (L + P.Δ))
    have hab : |(n : ℝ) * (qOf (s t) (L + P.Δ) - qOf (prim.s0 n ω) (L + P.Δ)) -
        (n : ℝ) * (qOf (s t1) (L + P.Δ) - qOf (prim.s0 n ω) (L + P.Δ))| < 1 := by
      rw [show (n : ℝ) * (qOf (s t) (L + P.Δ) - qOf (prim.s0 n ω) (L + P.Δ)) -
          (n : ℝ) * (qOf (s t1) (L + P.Δ) - qOf (prim.s0 n ω) (L + P.Δ)) =
          (n : ℝ) * ((qOf (s t) (L + P.Δ) - Q) - (qOf (s t1) (L + P.Δ) - Q)) by ring,
        abs_mul, abs_of_pos hnpos]
      have h1 := ht.2
      have h2 := ht1.2
      have : |(qOf (s t) (L + P.Δ) - Q) - (qOf (s t1) (L + P.Δ) - Q)| < 1 / n := by
        calc _ ≤ |qOf (s t) (L + P.Δ) - Q| + |qOf (s t1) (L + P.Δ) - Q| := abs_sub _ _
          _ < 1 / (2 * n) + 1 / (2 * n) := add_lt_add h1 h2
          _ = 1 / n := by field_simp; ring
      calc (n : ℝ) * |(qOf (s t) (L + P.Δ) - Q) - (qOf (s t1) (L + P.Δ) - Q)| < n * (1 / n) :=
            mul_lt_mul_of_pos_left this hnpos
        _ = 1 := by field_simp
    have h0 := IsZ.eq_zero_of_abs_lt_one hz hab
    have : (n : ℝ) * (qOf (s t) (L + P.Δ) - qOf (s t1) (L + P.Δ)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have hQeq : Q = qOf (s t1) (L + P.Δ) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hc.mono fun t h => h.symm))
  linarith [ht1.1.2]

/-- If `𝒩^λ_n(a) < j ≤ 𝒩^λ_n(b)`, the `j`-th arrival time lies strictly after `a`. -/
lemma arrivalTime_gt (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {j : ℕ} (hja : arrivalCount prim n ω a < j) (hjb : j ≤ arrivalCount prim n ω b) :
    a < arrivalTime prim n ω j := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases P.lam_nonneg.lt_or_eq with hlam | hlam
  · set c : ℝ := (n : ℝ) * P.lam with hc
    have hcpos : 0 < c := mul_pos hnpos hlam
    have hca : 0 ≤ c * a := mul_nonneg hcpos.le ha
    have hrc := (prim.N (0, 0, 0)).rightContinuous ω (c * a) hca
    have hpre : (fun x => (prim.N (0, 0, 0)).count x ω) ⁻¹'
        {(prim.N (0, 0, 0)).count (c * a) ω} ∈ 𝓝[≥] (c * a) :=
      hrc (IsOpen.mem_nhds (isOpen_discrete _) rfl)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hpre
    have hu' : c * a < u := hu
    have hcnt : ∀ t : ℝ, arrivalCount prim n ω t = (prim.N (0, 0, 0)).count (c * t) ω := by
      intro t; unfold arrivalCount; rw [hc]
    have hS : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ j ≤ arrivalCount prim n ω t}, u / c ≤ t := by
      intro t ht
      rw [div_le_iff₀ hcpos]
      by_contra hcon
      push Not at hcon
      have h2 := ht.2
      rw [hcnt] at h2 hja
      rcases le_or_gt t a with hta | hta
      · have := (prim.N (0, 0, 0)).mono ω (mul_nonneg hcpos.le ht.1)
          (mul_le_mul_of_nonneg_left hta hcpos.le)
        omega
      · have hmem : c * t ∈ Set.Ico (c * a) u :=
          ⟨mul_le_mul_of_nonneg_left hta.le hcpos.le, by linarith⟩
        have := hsub hmem
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
        omega
    have hne : ({t : ℝ | 0 ≤ t ∧ j ≤ arrivalCount prim n ω t}).Nonempty := ⟨b, le_trans ha hab, hjb⟩
    have hle : u / c ≤ arrivalTime prim n ω j := le_csInf hne hS
    have : a < u / c := by rw [lt_div_iff₀ hcpos]; linarith
    linarith
  · exfalso
    unfold arrivalCount at hja hjb
    rw [← hlam, mul_zero, zero_mul, (prim.N (0, 0, 0)).zero] at hja hjb
    omega

/-- Arrivals to `ν` are frozen on `[a, b]` if no arrival in `(a, b]` is routed to `ν`. -/
lemma arrivalsA_frozen (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (ℓ : ℝ → ℕ) (ν : Profile P.r) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : ∀ j, arrivalCount prim n ω a < j → j ≤ arrivalCount prim n ω b →
      routeInd P (prim.U j ω) (leftLimState s (arrivalTime prim n ω j))
        (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν) = 0) :
    arrivalsA prim n ω s ℓ b ν = arrivalsA prim n ω s ℓ a ν := by
  have hmono : arrivalCount prim n ω a ≤ arrivalCount prim n ω b := by
    unfold arrivalCount
    apply (prim.N (0, 0, 0)).mono ω
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg) ha
    · exact mul_le_mul_of_nonneg_left hab (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg)
  unfold arrivalsA
  congr 1
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc, Finset.Icc_add_one_left_eq_Ioc,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hmono,
    Finset.sum_eq_zero (s := Finset.Ioc (arrivalCount prim n ω a) _), add_zero]
  intro j hj
  rw [Finset.mem_Ioc] at hj
  exact hz j hj.1 hj.2

lemma routeInd_eq_zero_of_mid (u : ℝ) (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) (ℓ i : ℕ)
    (hq : qOf s ℓ < 1) (hi : ℓ ≤ total (P.enum i)) : routeInd P u s ℓ i = 0 := by
  unfold routeInd
  rw [if_neg (by omega)]
  have h3 : qOf s (ℓ + P.Δ) < 1 := lt_of_le_of_lt (qOf_antitone hs (by omega)) hq
  by_cases h2 : total (P.enum i) < ℓ + P.Δ
  · rw [if_pos h2, if_neg (by intro h; linarith [h.1])]
  · rw [if_neg h2, if_neg (by intro h; linarith [h.1])]

/-- Profiles with exactly `j` tasks. -/
def levProfiles (r j : ℕ) : Finset (Profile r) :=
  (lowProfiles r (j + 1)).filter (fun ν => j ≤ total ν)

lemma mem_levProfiles {r j : ℕ} {ν : Profile r} : ν ∈ levProfiles r j ↔ total ν = j := by
  unfold levProfiles
  rw [Finset.mem_filter, mem_lowProfiles]
  omega

lemma sum_low_succ {r : ℕ} (j : ℕ) (f : Profile r → ℝ) :
    ∑ ν ∈ lowProfiles r (j + 1), f ν = ∑ ν ∈ lowProfiles r j, f ν + ∑ ν ∈ levProfiles r j, f ν := by
  rw [← Finset.sum_filter_add_sum_filter_not (lowProfiles r (j + 1)) (fun ν => j ≤ total ν) f]
  have : (lowProfiles r (j + 1)).filter (fun ν => ¬ j ≤ total ν) = lowProfiles r j := by
    ext ν
    rw [Finset.mem_filter, mem_lowProfiles, mem_lowProfiles]
    omega
  rw [this, add_comm]
  rfl

/-- Exact column balance (21a) summed over `low (j+1)`. -/
lemma column_balance_eq {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {t : ℝ} (ht : 0 ≤ t)
    (j : ℕ) :
    ∑ ν ∈ lowProfiles P.r (j + 1), s t ν = ∑ ν ∈ lowProfiles P.r (j + 1), prim.s0 n ω ν -
      ∑ ν ∈ levProfiles P.r j, arrivalsA prim n ω s ℓ t ν +
      ∑ m : Fin P.r, ∑ ν ∈ levProfiles P.r (j + 1), depD prim n ω s t ν m := by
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
  have hdep : ∀ m : Fin P.r, ∑ ν ∈ (lowProfiles P.r (j + 1 + 1)).filter (fun ν => 0 < ν m),
      depD prim n ω s t ν m - ∑ ν ∈ lowProfiles P.r (j + 1), depD prim n ω s t ν m =
      ∑ ν ∈ levProfiles P.r (j + 1), depD prim n ω s t ν m := by
    intro m
    rw [Finset.sum_filter_of_ne (fun ν _ hne => ?_), sum_low_succ (j + 1)]
    · ring
    · by_contra hpos
      push Not at hpos
      exact hne (depD_eq_zero_of_zero prim n ω s t ν m (by omega))
  simp only [hdep] at heq
  rw [heq, sum_low_succ j (fun ν => arrivalsA prim n ω s ℓ t ν)]
  ring

/-- Increment identity at level `j + 1` when arrivals to level `j` are frozen on `[a, b]`. -/
lemma level_increment {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (j : ℕ)
    (hfr : ∀ ν ∈ levProfiles P.r j, arrivalsA prim n ω s ℓ b ν = arrivalsA prim n ω s ℓ a ν) :
    qOf (s b) (j + 1) - qOf (s a) (j + 1) =
      -∑ ν ∈ levProfiles P.r (j + 1), ∑ m : Fin P.r,
        (depD prim n ω s b ν m - depD prim n ω s a ν m) := by
  have e1 := column_balance_eq h (le_trans ha hab) j
  have e2 := column_balance_eq h ha j
  have hA : ∑ ν ∈ levProfiles P.r j, arrivalsA prim n ω s ℓ b ν =
      ∑ ν ∈ levProfiles P.r j, arrivalsA prim n ω s ℓ a ν := Finset.sum_congr rfl hfr
  have hD : ∑ ν ∈ levProfiles P.r (j + 1), ∑ m : Fin P.r,
        (depD prim n ω s b ν m - depD prim n ω s a ν m) =
      ∑ m : Fin P.r, ∑ ν ∈ levProfiles P.r (j + 1), depD prim n ω s b ν m -
        ∑ m : Fin P.r, ∑ ν ∈ levProfiles P.r (j + 1), depD prim n ω s a ν m := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_sub_distrib]
  unfold qOf
  rw [hD]
  linarith

end UnknownLoads.Coxian

-- ===== F_P18b =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

/-! ### Generic helpers -/

lemma tuo_sum {ι : Type*} (F : Finset ι) {G : ι → ℕ → ℝ → ℝ} {g : ι → ℝ → ℝ} {S : Set ℝ}
    (h : ∀ i ∈ F, TendstoUniformlyOn (G i) (g i) atTop S) :
    TendstoUniformlyOn (fun n t => ∑ i ∈ F, G i n t) (fun t => ∑ i ∈ F, g i t) atTop S := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => Eventually.of_forall
      (fun n x _ => by simpa using hε))
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma tuo_const_sub {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ} (c : ℝ)
    (h : TendstoUniformlyOn G g atTop S) :
    TendstoUniformlyOn (fun n t => c - G n t) (fun t => c - g t) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  have := hn x hx
  rw [Real.dist_eq] at this ⊢
  rw [show c - g x - (c - G n x) = -(g x - G n x) by ring, abs_neg]
  exact this

lemma lip_add {f g : ℝ → ℝ} {K K' : NNReal} {S : Set ℝ} (hf : LipschitzOnWith K f S)
    (hg : LipschitzOnWith K' g S) : LipschitzOnWith (K + K') (fun t => f t + g t) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h1 := hf.dist_le_mul x hx y hy
  have h2 := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq] at h1 h2 ⊢
  push_cast
  calc |f x + g x - (f y + g y)| ≤ |f x - f y| + |g x - g y| := by
        rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring]
        exact abs_add_le _ _
    _ ≤ _ := by linarith

lemma lip_const_sub {f : ℝ → ℝ} {K : NNReal} {S : Set ℝ} (c : ℝ) (hf : LipschitzOnWith K f S) :
    LipschitzOnWith K (fun t => c - f t) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h1 := hf.dist_le_mul x hx y hy
  rw [Real.dist_eq] at h1 ⊢
  rw [show c - f x - (c - f y) = -(f x - f y) by ring, abs_neg]
  exact h1

lemma lip_sum {ι : Type*} (F : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (h : ∀ i ∈ F, ∃ K : NNReal, LipschitzOnWith K (f i) S) :
    ∃ K : NNReal, LipschitzOnWith K (fun t => ∑ i ∈ F, f i t) S := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0, LipschitzOnWith.of_dist_le_mul (fun x _ y _ => by simp)⟩
  | insert a F ha ih =>
    obtain ⟨K1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨K2, h2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨K1 + K2, ?_⟩
    simp only [Finset.sum_insert ha]
    exact lip_add h1 h2

lemma sum_Icc_eq_range (f : ℕ → ℝ) (c d : ℕ) :
    ∑ i ∈ Finset.Icc (c + 1) (c + d), f i = ∑ i ∈ Finset.range d, f (c + i + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show c + (d + 1) = c + d + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ]

/-- Abel summation for level weights. -/
lemma abel_levels (Q : ℕ → ℝ) (c d : ℕ) :
    ∑ i ∈ Finset.range d, ((c + i + 1 : ℕ) : ℝ) * (Q (c + i + 1) - Q (c + i + 1 + 1)) =
      ∑ i ∈ Finset.range d, Q (c + i + 1) + (c : ℝ) * Q (c + 1) - ((c + d : ℕ) : ℝ) * Q (c + d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show c + (d + 1) + 1 = c + d + 1 + 1 by ring]
    push_cast
    ring

lemma eta_le (P : Params) (m : Fin P.r) : eta P ≤ (1 - P.p m) * P.μ m :=
  Finset.inf'_le _ (Finset.mem_univ m)

lemma eta_nonneg (P : Params) : 0 ≤ eta P :=
  Finset.le_inf' _ _ (fun m _ => mul_nonneg (sub_nonneg.mpr (p_le_one P m)) (P.μ_pos m).le)

lemma qOf_sub_succ {r : ℕ} (s : Profile r → ℝ) (j : ℕ) :
    qOf s j - qOf s (j + 1) = ∑ ν ∈ levProfiles r j, s ν := by
  unfold qOf
  rw [sum_low_succ j]
  ring

/-- Pointwise rate bound: departures from levels `c+1, …, c+d` occur at rate at least `η`
times the level-weighted mass. -/
lemma level_rate_bound (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) (c d : ℕ) :
    eta P * ∑ i ∈ Finset.range d, ((c + i + 1 : ℕ) : ℝ) * (qOf s (c + i + 1) - qOf s (c + i + 1 + 1)) ≤
      ∑ i ∈ Finset.range d, ∑ ν ∈ levProfiles P.r (c + i + 1), ∑ m : Fin P.r,
        (1 - P.p m) * P.μ m * (ν m : ℝ) * s ν := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [qOf_sub_succ, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ν hν
  have htot : ((c + i + 1 : ℕ) : ℝ) = ∑ m : Fin P.r, (ν m : ℝ) := by
    rw [← mem_levProfiles.mp hν]
    unfold total
    push_cast
    rfl
  rw [htot, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  have h1 := eta_le P m
  have h2 : 0 ≤ (ν m : ℝ) * s ν := mul_nonneg (Nat.cast_nonneg _) (hs ν)
  calc eta P * ((ν m : ℝ) * s ν) ≤ (1 - P.p m) * P.μ m * ((ν m : ℝ) * s ν) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by ring

/-- From an integral increment bound to a pointwise derivative bound. -/
lemma deriv_le_of_incr {F g : ℝ → ℝ} {α β τ : ℝ} (hτ : τ ∈ Set.Ioo α β)
    (hF : DifferentiableAt ℝ F τ) (hg : ContinuousOn g (Set.Icc α β))
    (hinc : ∀ a b, α ≤ a → a ≤ b → b ≤ β → F b - F a ≤ -∫ ζ in a..b, g ζ) :
    deriv F τ ≤ -g τ := by
  have hint : ∀ x ∈ Set.Icc α β, IntervalIntegrable g volume α x := by
    intro x hx
    apply (hg.mono _).intervalIntegrable
    rw [Set.uIcc_of_le hx.1]
    exact Set.Icc_subset_Icc le_rfl hx.2
  have hmeas : StronglyMeasurableAtFilter g (𝓝 τ) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Set.Ioo_subset_Icc_self) τ hτ
  have hca : ContinuousAt g τ := hg.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
  have hG : HasDerivAt (fun x => F x + ∫ ζ in α..x, g ζ) (deriv F τ + g τ) τ :=
    hF.hasDerivAt.add (intervalIntegral.integral_hasDerivAt_right
      (hint τ ⟨hτ.1.le, hτ.2.le⟩) hmeas hca)
  have hs : Tendsto (slope (fun x => F x + ∫ ζ in α..x, g ζ) τ) (𝓝[>] τ)
      (𝓝 (deriv F τ + g τ)) :=
    hG.tendsto_slope.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  have : deriv F τ + g τ ≤ 0 := by
    apply le_of_tendsto hs
    filter_upwards [Ioo_mem_nhdsGT hτ.2] with y hy
    rw [slope_def_field]
    have hyα : y ∈ Set.Icc α β := ⟨by linarith [hτ.1, hy.1], hy.2.le⟩
    have key := intervalIntegral.integral_interval_sub_left (hint y hyα)
      (hint τ ⟨hτ.1.le, hτ.2.le⟩)
    have hi := hinc τ y hτ.1.le hy.1.le hy.2.le
    have hnum : (F y + ∫ ζ in α..y, g ζ) - (F τ + ∫ ζ in α..τ, g ζ) ≤ 0 := by
      rw [show (F y + ∫ ζ in α..y, g ζ) - (F τ + ∫ ζ in α..τ, g ζ) =
        (F y - F τ) + ((∫ ζ in α..y, g ζ) - ∫ ζ in α..τ, g ζ) by ring, key]
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith [hy.1])
  linarith

lemma ae_deriv_le_of_incr {F g : ℝ → ℝ} {α β : ℝ} {K : NNReal}
    (hF : LipschitzOnWith K F (Set.Icc α β)) (hg : ContinuousOn g (Set.Icc α β))
    (hinc : ∀ a b, α ≤ a → a ≤ b → b ≤ β → F b - F a ≤ -∫ ζ in a..b, g ζ) :
    ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Set.Icc α β → deriv F τ ≤ -g τ := by
  have h1 := hF.ae_differentiableWithinAt_of_mem_real
  have h2 : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∉ ({α, β} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (Set.Finite.measure_zero (Set.toFinite _) _)
  filter_upwards [h1, h2] with τ hd hne hτ
  have hτ' : τ ∈ Set.Ioo α β := by
    refine ⟨lt_of_le_of_ne hτ.1 (fun h => hne (by simp [h])),
      lt_of_le_of_ne hτ.2 (fun h => hne (by simp [h]))⟩
  exact deriv_le_of_incr hτ' ((hd hτ).differentiableAt (Icc_mem_nhds hτ'.1 hτ'.2)) hg hinc

end UnknownLoads.Coxian

-- ===== F_P18c =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

lemma intervalIntegrable_of_contOn {f : ℝ → ℝ} {T a b : ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haT : a ≤ T) (hbT : b ≤ T) : IntervalIntegrable f volume a b := by
  apply (hf.mono _).intervalIntegrable
  intro x hx
  rcases Set.mem_uIcc.mp hx with h | h
  · exact ⟨le_trans ha h.1, le_trans h.2 hbT⟩
  · exact ⟨le_trans hb h.1, le_trans h.2 haT⟩

/-- (24c) along a `ϱ`-convergent subsequence: `𝒟_k(t, ν, m) → ∫_0^t (1-p_m) μ_m ν(m) s(τ, ν) dτ`. -/
lemma dep_limit (sys : System P Ω μP) {ω : Ω} {T : ℝ}
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (hc : ∀ (ν : Profile P.r) (i : Fin P.r) (j : Fin 2),
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ((sys.N (ν, i.succ, j)).count ((n : ℝ) * t) ω : ℝ) / n)
        (fun t => t) atTop (Set.Icc 0 (P.μ i * (ν i : ℝ) * T)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {sL : ℝ → Profile P.r → ℝ}
    (ha : RhoConverges (fun k => sys.s (φ k) ω) sL T)
    (hcont : ∀ ν, ContinuousOn (fun t => sL t ν) (Set.Icc 0 T))
    (ν : Profile P.r) (m : Fin P.r) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun k => sys.D (φ k) ω t ν m) atTop
      (𝓝 (∫ τ in (0 : ℝ)..t, (1 - P.p m) * P.μ m * (ν m : ℝ) * sL τ ν)) := by
  set c : ℝ := (1 - P.p m) * P.μ m * (ν m : ℝ) with hcdef
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (sub_nonneg.mpr (p_le_one P m)) (P.μ_pos m).le)
    (Nat.cast_nonneg _)
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hφ1 : ∀ᶠ k in atTop, 1 ≤ φ k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact le_trans hk (hφ.id_le k)
  set x : ℕ → ℝ := fun k => ∫ τ in (0 : ℝ)..t, c * sys.s (φ k) ω τ ν with hxdef
  set I : ℝ := ∫ τ in (0 : ℝ)..t, c * sL τ ν with hIdef
  have hLint : IntervalIntegrable (fun τ => c * sL τ ν) volume 0 t :=
    (intervalIntegrable_of_contOn (hcont ν) le_rfl ht.1 hT ht.2).const_mul c
  have hx : Tendsto x atTop (𝓝 I) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hu := Metric.tendstoUniformlyOn_iff.mp (ha ν) (ε / (c * T + 1)) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.and hφ1)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hk1, hk2⟩ := hN k hk
    have h := hsol (φ k) hk2
    have hkint : IntervalIntegrable (fun τ => c * sys.s (φ k) ω τ ν) volume 0 t :=
      (intervalIntegrable_cadlag (h.2.2.1 ν) (M := 1) (fun τ hτ => by
        rw [abs_le]; constructor <;> linarith [((h.1 τ hτ).1 ν).1, ((h.1 τ hτ).1 ν).2])
        0 t le_rfl ht.1).const_mul c
    rw [Real.dist_eq]
    simp only [hxdef, hIdef]
    rw [← intervalIntegral.integral_sub hkint hLint]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun τ => c * sys.s (φ k) ω τ ν - c * sL τ ν) (C := c * (ε / (c * T + 1))) (by
        intro y hy
        rw [Set.uIoc_of_le ht.1] at hy
        have hyT : y ∈ Set.Icc 0 T := ⟨hy.1.le, le_trans hy.2 ht.2⟩
        have := hk1 y hyT
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs, show c * sys.s (φ k) ω y ν - c * sL y ν =
          c * -(sL y ν - sys.s (φ k) ω y ν) by ring, abs_mul, abs_neg, abs_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left this.le hc0)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hb
    calc |∫ τ in (0 : ℝ)..t, (c * sys.s (φ k) ω τ ν - c * sL τ ν)|
        ≤ c * (ε / (c * T + 1)) * t := hb
      _ ≤ c * (ε / (c * T + 1)) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = ε * (c * T / (c * T + 1)) := by ring
      _ < ε * 1 := by
          apply mul_lt_mul_of_pos_left _ hε
          rw [div_lt_one (by positivity)]; linarith
      _ = ε := mul_one ε
  -- the inner clocks stay in `[0, μ_m ν(m) T]`
  obtain ⟨hcl1, -⟩ := clock_bounds sys hsol ν m (T := T) (sub_nonneg.mpr (p_le_one P m))
    (by linarith [p_nonneg P m])
  have hxin : ∀ᶠ k in atTop, x k ∈ Set.Icc 0 (P.μ m * (ν m : ℝ) * T) := by
    filter_upwards [hφ.tendsto_atTop.eventually hcl1] with k hk
    exact hk t ht
  have hF : TendstoUniformlyOn
      (fun (k : ℕ) (y : ℝ) => ((sys.N (ν, m.succ, 1)).count ((φ k : ℝ) * y) ω : ℝ) / (φ k))
      (fun y => y) atTop (Set.Icc 0 (P.μ m * (ν m : ℝ) * T)) :=
    fun u hu => hφ.tendsto_atTop.eventually (hc ν m 1 u hu)
  have hlim := hF.tendsto_comp continuousWithinAt_id
    (tendsto_nhdsWithin_iff.mpr ⟨hx, hxin⟩)
  apply hlim.congr
  intro k
  simp only [System.D, depD, hxdef, one_div_mul_eq_div]
  rfl

/-- Limit form of the level-increment identity. -/
lemma limit_level (sys : System P Ω μP) {ω : Ω} {T : ℝ}
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (hc : ∀ (ν : Profile P.r) (i : Fin P.r) (j : Fin 2),
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ((sys.N (ν, i.succ, j)).count ((n : ℝ) * t) ω : ℝ) / n)
        (fun t => t) atTop (Set.Icc 0 (P.μ i * (ν i : ℝ) * T)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {sL : ℝ → Profile P.r → ℝ}
    (ha : RhoConverges (fun k => sys.s (φ k) ω) sL T)
    (hcont : ∀ ν, ContinuousOn (fun t => sL t ν) (Set.Icc 0 T))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (j : ℕ)
    (hfr : ∀ᶠ k in atTop, ∀ ν ∈ levProfiles P.r j, sys.A (φ k) ω b ν = sys.A (φ k) ω a ν) :
    qOf (sL b) (j + 1) - qOf (sL a) (j + 1) =
      -∑ ν ∈ levProfiles P.r (j + 1), ∑ m : Fin P.r,
        ∫ τ in a..b, (1 - P.p m) * P.μ m * (ν m : ℝ) * sL τ ν := by
  have haT : a ≤ T := le_trans hab hbT
  have hb0 : 0 ≤ b := le_trans ha0 hab
  have hT : (0 : ℝ) ≤ T := le_trans hb0 hbT
  have hq : ∀ t ∈ Set.Icc 0 T, Tendsto (fun k => qOf (sys.s (φ k) ω t) (j + 1)) atTop
      (𝓝 (qOf (sL t) (j + 1))) := by
    intro t ht
    unfold qOf
    exact tendsto_const_nhds.sub (tendsto_finsetSum _ (fun ν _ => (ha ν).tendsto_at ht))
  have h1 := (hq b ⟨hb0, hbT⟩).sub (hq a ⟨ha0, haT⟩)
  have h2 : Tendsto (fun k => -∑ ν ∈ levProfiles P.r (j + 1), ∑ m : Fin P.r,
      (sys.D (φ k) ω b ν m - sys.D (φ k) ω a ν m)) atTop
      (𝓝 (-∑ ν ∈ levProfiles P.r (j + 1), ∑ m : Fin P.r,
        ((∫ τ in (0 : ℝ)..b, (1 - P.p m) * P.μ m * (ν m : ℝ) * sL τ ν) -
          ∫ τ in (0 : ℝ)..a, (1 - P.p m) * P.μ m * (ν m : ℝ) * sL τ ν))) := by
    apply Tendsto.neg
    apply tendsto_finsetSum
    intro ν _
    apply tendsto_finsetSum
    intro m _
    exact (dep_limit sys hsol hc hφ ha hcont ν m ⟨hb0, hbT⟩).sub
      (dep_limit sys hsol hc hφ ha hcont ν m ⟨ha0, haT⟩)
  have heq : ∀ᶠ k in atTop, qOf (sys.s (φ k) ω b) (j + 1) - qOf (sys.s (φ k) ω a) (j + 1) =
      -∑ ν ∈ levProfiles P.r (j + 1), ∑ m : Fin P.r,
        (sys.D (φ k) ω b ν m - sys.D (φ k) ω a ν m) := by
    filter_upwards [hfr, eventually_ge_atTop 1] with k hk hk1
    exact level_increment (hsol (φ k) (le_trans hk1 (hφ.id_le k))) ha0 hab j hk
  have := tendsto_nhds_unique h1 (h2.congr' (heq.mono fun k h => h.symm))
  rw [this]
  congr 1
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro m _
  have hi : ∀ x y, 0 ≤ x → 0 ≤ y → x ≤ T → y ≤ T → IntervalIntegrable
      (fun τ => (1 - P.p m) * P.μ m * (ν m : ℝ) * sL τ ν) volume x y := fun x y hx hy hxT hyT =>
    (intervalIntegrable_of_contOn (hcont ν) hx hy hxT hyT).const_mul _
  exact intervalIntegral.integral_interval_sub_left (hi 0 b le_rfl hb0 hT hbT) (hi 0 a le_rfl ha0 hT haT)

end UnknownLoads.Coxian

-- ===== G_P17a =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

variable {P : Params}

/-! ### Exact routing: every arrival is dispatched to exactly one profile -/

lemma partialMassBelow_succ (s : Profile P.r → ℝ) (L i : ℕ) :
    partialMassBelow P s L (i + 1) = partialMassBelow P s L i +
      (if total (P.enum i) < L then s (P.enum i) else 0) := by
  unfold partialMassBelow
  rw [Finset.sum_range_succ]

lemma partialMass_succ (s : Profile P.r → ℝ) (i : ℕ) :
    partialMass P s (i + 1) = partialMass P s i + s (P.enum i) := by
  unfold partialMass
  rw [Finset.sum_range_succ]

lemma pos_of_mem_intervalJ {s : Profile P.r → ℝ} {L i : ℕ} {u : ℝ}
    (h : u ∈ intervalJ P s L i) : total (P.enum i) < L ∧ 0 < s (P.enum i) := by
  unfold intervalJ at h
  split_ifs at h with hq
  · have hc : 0 < 1 - qOf s L := by linarith
    have hlt : partialMassBelow P s L i / (1 - qOf s L) <
        partialMassBelow P s L (i + 1) / (1 - qOf s L) := lt_of_le_of_lt h.1 h.2
    rw [div_lt_div_iff_of_pos_right hc, partialMassBelow_succ] at hlt
    by_cases ht : total (P.enum i) < L
    · rw [if_pos ht] at hlt
      exact ⟨ht, by linarith⟩
    · rw [if_neg ht] at hlt
      linarith
  · exact absurd h (Set.notMem_empty u)

lemma pos_of_mem_intervalI {s : Profile P.r → ℝ} {i : ℕ} {u : ℝ}
    (h : u ∈ intervalI P s i) : 0 < s (P.enum i) := by
  unfold intervalI at h
  have hlt := lt_of_le_of_lt h.1 h.2
  rw [partialMass_succ] at hlt
  linarith

lemma routeInd_pos (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ) (h : routeInd P u s ℓ i = 1) :
    0 < s (P.enum i) := by
  rcases (routeInd_eq_one_iff u s ℓ i).mp h with h1 | h2 | h3
  · exact (pos_of_mem_intervalJ h1.2).2
  · exact (pos_of_mem_intervalJ h2.2.2.2).2
  · exact pos_of_mem_intervalI h3.2.2

lemma partialMassBelow_eq_sum (s : Profile P.r → ℝ) (L i0 : ℕ)
    (hi0 : ∀ ν ∈ lowProfiles P.r L, P.enum.symm ν < i0) :
    partialMassBelow P s L i0 = ∑ ν ∈ lowProfiles P.r L, s ν := by
  unfold partialMassBelow
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun k => P.enum k) (fun ν => P.enum.symm ν)
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter] at hk
    simp only [Finset.mem_coe, mem_lowProfiles]
    exact hk.2
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Equiv.apply_symm_apply]
    exact ⟨hi0 ν hν, mem_lowProfiles.mp hν⟩
  · intro k _; simp
  · intro ν _; simp
  · intro k _; rfl

lemma exists_mem_intervalJ (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) (s : Profile P.r → ℝ)
    (hs : ∀ ν, 0 ≤ s ν) (L : ℕ) (hq : qOf s L < 1) : ∃ i, u ∈ intervalJ P s L i := by
  classical
  set c := 1 - qOf s L with hcdef
  have hc : 0 < c := by linarith
  have hcsum : c = ∑ ν ∈ lowProfiles P.r L, s ν := by rw [hcdef]; unfold qOf; ring
  set i0 := (lowProfiles P.r L).sup (fun ν => P.enum.symm ν) + 1 with hi0def
  have hi0 : ∀ ν ∈ lowProfiles P.r L, P.enum.symm ν < i0 := by
    intro ν hν
    have h := Finset.le_sup (f := fun ν => P.enum.symm ν) hν
    rw [hi0def]
    exact Nat.lt_succ_of_le h
  have hPM : partialMassBelow P s L i0 = c := by
    rw [partialMassBelow_eq_sum s L i0 hi0, hcsum]
  have hex : ∃ i, u * c < partialMassBelow P s L (i + 1) := by
    refine ⟨i0, ?_⟩
    have hmono := partialMassBelow_mono (P := P) s hs L (show i0 ≤ i0 + 1 by omega)
    have : u * c < c := by nlinarith [hu.2]
    linarith
  refine ⟨Nat.find hex, ?_⟩
  unfold intervalJ
  rw [if_pos hq]
  constructor
  · rw [div_le_iff₀ hc]
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      unfold partialMassBelow
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg hu.1 hc.le
    · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
      have := Nat.find_min hex (show j < Nat.find hex by omega)
      push Not at this
      rw [hj]
      exact this
  · rw [lt_div_iff₀ hc]
    exact Nat.find_spec hex

lemma exists_route (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) (s : Profile P.r → ℝ)
    (hs : ∀ ν, 0 ≤ s ν) (ℓ : ℕ) (hq : qOf s (ℓ + P.Δ) < 1) : ∃ i, routeInd P u s ℓ i = 1 := by
  by_cases hℓ : qOf s ℓ < 1
  · obtain ⟨i, hi⟩ := exists_mem_intervalJ u hu s hs ℓ hℓ
    exact ⟨i, (routeInd_eq_one_iff u s ℓ i).mpr (Or.inl ⟨(pos_of_mem_intervalJ hi).1, hi⟩)⟩
  · have hq1 : qOf s ℓ = 1 := le_antisymm (qOf_le_one hs ℓ) (not_lt.mp hℓ)
    obtain ⟨i, hi⟩ := exists_mem_intervalJ u hu s hs (ℓ + P.Δ) hq
    have hp := pos_of_mem_intervalJ hi
    have hge : ℓ ≤ total (P.enum i) := by
      by_contra hlt
      push Not at hlt
      have h0 : ∑ ν ∈ lowProfiles P.r ℓ, s ν = 0 := by unfold qOf at hq1; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun ν _ => hs ν)).mp h0 (P.enum i)
        (mem_lowProfiles.mpr hlt)
      linarith [hp.2]
    exact ⟨i, (routeInd_eq_one_iff u s ℓ i).mpr (Or.inr (Or.inl ⟨hge, hp.1, hq1, hi⟩))⟩

/-- Exact routing: the indicators over all profiles of the support sum to one. -/
lemma route_sum_eq_one (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) (s : Profile P.r → ℝ)
    (hs : ∀ ν, 0 ≤ s ν) (K : ℕ) (hsupp : ∀ ν, K ≤ total ν → s ν = 0) (ℓ : ℕ)
    (hq : qOf s (ℓ + P.Δ) < 1) :
    ∑ ν ∈ lowProfiles P.r K, routeInd P u s ℓ (P.enum.symm ν) = 1 := by
  obtain ⟨i, hi⟩ := exists_route u hu s hs ℓ hq
  have hpos := routeInd_pos u s ℓ i hi
  have hmem : P.enum i ∈ lowProfiles P.r K := by
    rw [mem_lowProfiles]
    by_contra h
    push Not at h
    have := hsupp _ h
    linarith
  rw [Finset.sum_eq_single (P.enum i)]
  · rw [P.enum.symm_apply_apply]; exact hi
  · intro ν _ hne
    exact routeInd_excl u s hs ℓ (fun h => hne (by rw [h, Equiv.apply_symm_apply])) hi
  · intro h; exact absurd hmem h

/-! ### Layer-cake formula for the total mass -/

lemma sum_low_levels {r : ℕ} (K : ℕ) (f : Profile r → ℝ) :
    ∑ ν ∈ lowProfiles r K, f ν = ∑ j ∈ Finset.range K, ∑ ν ∈ levProfiles r j, f ν := by
  induction K with
  | zero =>
    have : lowProfiles r 0 = ∅ := by ext ν; simp [mem_lowProfiles]
    simp [this]
  | succ K ih => rw [sum_low_succ, ih, Finset.sum_range_succ]

lemma uMass_eq_total_sum {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) :
    uMass s = ∑ ν ∈ lowProfiles r (K + 1), (total ν : ℝ) * s ν := by
  rw [uMass_eq_sum hs hK, sum_low_levels, Finset.sum_range_succ']
  have hlev : ∀ j, ∑ ν ∈ levProfiles r j, (total ν : ℝ) * s ν =
      (j : ℝ) * (qOf s j - qOf s (j + 1)) := by
    intro j
    rw [qOf_sub_succ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν hν
    rw [mem_levProfiles.mp hν]
  simp only [hlev]
  have hab := abel_levels (qOf s) 0 K
  simp only [zero_add, Nat.cast_zero, zero_mul, add_zero, Nat.cast_add] at hab
  rw [qOf_eq_zero_of_support hs hK (le_refl (K + 1)), mul_zero, sub_zero] at hab
  push_cast at hab ⊢
  rw [zero_mul, add_zero]
  linarith

end UnknownLoads.Coxian

-- ===== G_P17b =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

/-! ### Weights of shifted profiles -/

lemma w_update_succ {r : ℕ} (ν : Profile r) (m m' : Fin r) :
    ((Function.update ν m' (ν m' + 1) m : ℕ) : ℝ) = (ν m : ℝ) + if m = m' then 1 else 0 := by
  by_cases h : m = m'
  · subst h; simp
  · simp [Function.update_of_ne h, h]

lemma w_update_pred {r : ℕ} (ν : Profile r) (m m' : Fin r) (hp : 0 < ν m') :
    ((Function.update ν m' (ν m' - 1) m : ℕ) : ℝ) = (ν m : ℝ) - if m = m' then 1 else 0 := by
  by_cases h : m = m'
  · subst h
    simp only [Function.update_self, if_true]
    rw [Nat.cast_sub (by omega)]
    simp
  · simp [Function.update_of_ne h, h]

lemma w_update_swap {r : ℕ} (ν : Profile r) (m m' m'' : Fin r) (hne : m' ≠ m'')
    (hp : 0 < ν m') :
    ((Function.update (Function.update ν m'' (ν m'' + 1)) m' (ν m' - 1) m : ℕ) : ℝ) =
      (ν m : ℝ) + (if m = m'' then 1 else 0) - (if m = m' then 1 else 0) := by
  by_cases h : m = m'
  · subst h
    have h2 : m ≠ m'' := hne
    simp only [Function.update_self, if_true, if_neg h2]
    rw [Nat.cast_sub (by omega)]
    simp
  · rw [Function.update_of_ne h, if_neg h]
    by_cases h' : m = m''
    · subst h'; simp
    · simp [Function.update_of_ne h', h']

section Path

variable {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω} {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ}

lemma solves_at_zero (h : Solves prim n ω s ℓ) (ν : Profile P.r) : s 0 ν = prim.s0 n ω ν := by
  have hA : ∀ ν, arrivalsA prim n ω s ℓ 0 ν = 0 := by
    intro ν; unfold arrivalsA arrivalCount; simp [(prim.N _).zero]
  have hP : ∀ ν m, transP prim n ω s 0 ν m = 0 := by
    intro ν m; unfold transP; simp [(prim.N _).zero]
  have hD : ∀ ν m, depD prim n ω s 0 ν m = 0 := by
    intro ν m; unfold depD; simp [(prim.N _).zero]
  rw [h.2.2.2.2.1 0 le_rfl ν]
  unfold arrivalsBar transBar depBar
  simp [hA, hP, hD]

lemma leftLim_zero_of_supp (h : Solves prim n ω s ℓ) {T : ℝ} {BT : ℕ}
    (hsupp : ∀ t ∈ Set.Icc 0 T, ∀ ν, BT + 1 ≤ total ν → s t ν = 0) {σ : ℝ} (hσ : 0 < σ)
    (hσT : σ ≤ T) (ν : Profile P.r) (hν : BT + 1 ≤ total ν) : leftLimState s σ ν = 0 := by
  have hlim := tendsto_leftLim_of_cadlag (h.2.2.1 ν) hσ
  have hev : ∀ᶠ t in 𝓝[<] σ, s t ν = 0 := by
    filter_upwards [Ioo_mem_nhdsLT hσ] with t ht
    exact hsupp t ⟨ht.1.le, by linarith [ht.2]⟩ ν hν
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun t h => h.symm))

lemma arrivalsA_eq_zero_of_supp (hn : 1 ≤ n) (h : Solves prim n ω s ℓ) {T : ℝ} {BT : ℕ}
    (hsupp : ∀ t ∈ Set.Icc 0 T, ∀ ν, BT + 1 ≤ total ν → s t ν = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (ν : Profile P.r) (hν : BT + 1 ≤ total ν) : arrivalsA prim n ω s ℓ t ν = 0 := by
  unfold arrivalsA
  rw [Finset.sum_eq_zero, mul_zero]
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hσ := arrivalTime_pos_le prim hn ω ht.1 hj.1 hj.2
  rcases routeInd_mem (prim.U j ω) (leftLimState s (arrivalTime prim n ω j))
    (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν) with h0 | h1
  · exact h0
  · have hpos := routeInd_pos _ _ _ _ h1
    rw [Equiv.apply_symm_apply] at hpos
    rw [leftLim_zero_of_supp h hsupp hσ.1 (le_trans hσ.2 ht.2) ν hν] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- Every arrival up to time `t` is routed to exactly one profile of the support. -/
lemma sum_arrivalsA_eq (hn : 1 ≤ n) (h : Solves prim n ω s ℓ) {T : ℝ} {BT : ℕ}
    (hsupp : ∀ t ∈ Set.Icc 0 T, ∀ ν, BT + 1 ≤ total ν → s t ν = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ ν ∈ lowProfiles P.r (BT + 1), arrivalsA prim n ω s ℓ t ν =
      (arrivalCount prim n ω t : ℝ) / n := by
  unfold arrivalsA
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hone : ∀ j ∈ Finset.Icc 1 (arrivalCount prim n ω t),
      ∑ ν ∈ lowProfiles P.r (BT + 1), routeInd P (prim.U j ω)
        (leftLimState s (arrivalTime prim n ω j)) (Function.leftLim ℓ (arrivalTime prim n ω j))
        (P.enum.symm ν) = 1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hσ := arrivalTime_pos_le prim hn ω ht.1 hj.1 hj.2
    have hU : prim.U j ω ∈ Set.Ico (0 : ℝ) 1 := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact prim.U_mem j' ω
    exact route_sum_eq_one _ hU _ (leftLimState_nonneg h hσ.1) (BT + 1)
      (fun ν hν => leftLim_zero_of_supp h hsupp hσ.1 (le_trans hσ.2 ht.2) ν hν) _
      (qOf_leftLim_lt_one hn h hσ.1)
  rw [Finset.sum_congr rfl hone]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  rw [Nat.add_sub_cancel]
  ring

lemma clock_zero_of_supp {T : ℝ} {BT : ℕ}
    (hsupp : ∀ t ∈ Set.Icc 0 T, ∀ ν, BT + 1 ≤ total ν → s t ν = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (ν : Profile P.r) (hν : BT + 1 ≤ total ν) (c : ℝ) :
    ∫ τ in (0 : ℝ)..t, c * s τ ν = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun τ hτ => by
    rw [Set.uIcc_of_le ht.1] at hτ
    simp only
    rw [hsupp τ ⟨hτ.1, le_trans hτ.2 ht.2⟩ ν hν, mul_zero])]
  simp

lemma depD_eq_zero_of_supp {T : ℝ} {BT : ℕ}
    (hsupp : ∀ t ∈ Set.Icc 0 T, ∀ ν, BT + 1 ≤ total ν → s t ν = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (ν : Profile P.r) (hν : BT + 1 ≤ total ν) (m : Fin P.r) : depD prim n ω s t ν m = 0 := by
  unfold depD
  rw [clock_zero_of_supp hsupp ht ν hν, mul_zero, (prim.N _).zero]
  simp

lemma transP_eq_zero_of_supp {T : ℝ} {BT : ℕ}
    (hsupp : ∀ t ∈ Set.Icc 0 T, ∀ ν, BT + 1 ≤ total ν → s t ν = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (ν : Profile P.r) (hν : BT + 1 ≤ total ν) (m : Fin P.r) : transP prim n ω s t ν m = 0 := by
  unfold transP
  rw [clock_zero_of_supp hsupp ht ν hν, mul_zero, (prim.N _).zero]
  simp

lemma transP_last (t : ℝ) (ν : Profile P.r) (m : Fin P.r) (hm : m.val + 1 = P.r) :
    transP prim n ω s t ν m = 0 := by
  unfold transP
  rw [P.p_last m hm]
  simp [(prim.N _).zero]

/-- The phase-`m` mass identity (32) over the support `low (BT + 2)`. -/
lemma phase_identity (hn : 1 ≤ n) (h : Solves prim n ω s ℓ) {T : ℝ} {BT : ℕ}
    (hsupp : ∀ t ∈ Set.Icc 0 T, ∀ ν, BT + 1 ≤ total ν → s t ν = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (m : Fin P.r) :
    ∑ ν ∈ lowProfiles P.r (BT + 2), (ν m : ℝ) * s t ν =
      ∑ ν ∈ lowProfiles P.r (BT + 2), (ν m : ℝ) * prim.s0 n ω ν +
      (if m = firstPhase P then (arrivalCount prim n ω t : ℝ) / n else 0) +
      ∑ m' : Fin P.r, ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
        ∑ ν ∈ lowProfiles P.r (BT + 2), transP prim n ω s t ν m' -
      ∑ ν ∈ lowProfiles P.r (BT + 2), depD prim n ω s t ν m := by
  set K := BT + 2 with hK
  have heq : ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * s t ν =
      ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * prim.s0 n ω ν +
      ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * arrivalsBar prim n ω s ℓ t ν +
      ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * transBar prim n ω s t ν +
      ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * depBar prim n ω s t ν := by
    simp only [← Finset.sum_add_distrib, ← mul_add]
    apply Finset.sum_congr rfl
    intro ν _
    rw [h.2.2.2.2.1 t ht.1 ν]
  -- arrivals
  have hA : ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * arrivalsBar prim n ω s ℓ t ν =
      if m = firstPhase P then (arrivalCount prim n ω t : ℝ) / n else 0 := by
    rw [sum_arrivalsBar]
    simp only [w_update_succ, add_mul]
    rw [Finset.sum_add_distrib, show K - 1 = BT + 1 by omega, show K = BT + 1 + 1 by omega,
      sum_low_succ (BT + 1) (fun ν => (ν m : ℝ) * arrivalsA prim n ω s ℓ t ν)]
    have hz : ∑ ν ∈ levProfiles P.r (BT + 1), (ν m : ℝ) * arrivalsA prim n ω s ℓ t ν = 0 := by
      apply Finset.sum_eq_zero
      intro ν hν
      rw [arrivalsA_eq_zero_of_supp hn h hsupp ht ν (by rw [mem_levProfiles.mp hν]), mul_zero]
    rw [hz]
    by_cases hm : m = firstPhase P
    · simp only [hm, if_true, one_mul]
      rw [sum_arrivalsA_eq hn h hsupp ht]
      ring
    · simp only [hm, if_false, zero_mul, Finset.sum_const_zero]
      ring
  -- departures
  have hD : ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * depBar prim n ω s t ν =
      -∑ ν ∈ lowProfiles P.r K, depD prim n ω s t ν m := by
    rw [sum_depBar]
    have hm' : ∀ m' : Fin P.r,
        ∑ ν ∈ (lowProfiles P.r (K + 1)).filter (fun ν => 0 < ν m'),
          ((Function.update ν m' (ν m' - 1) m : ℕ) : ℝ) * depD prim n ω s t ν m' -
        ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * depD prim n ω s t ν m' =
        -(if m = m' then ∑ ν ∈ lowProfiles P.r K, depD prim n ω s t ν m' else 0) := by
      intro m'
      have e1 : ∑ ν ∈ (lowProfiles P.r (K + 1)).filter (fun ν => 0 < ν m'),
          ((Function.update ν m' (ν m' - 1) m : ℕ) : ℝ) * depD prim n ω s t ν m' =
          ∑ ν ∈ lowProfiles P.r (K + 1),
            ((ν m : ℝ) - if m = m' then 1 else 0) * depD prim n ω s t ν m' := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro ν _
        by_cases hp : 0 < ν m'
        · rw [if_pos hp, w_update_pred ν m m' hp]
        · rw [if_neg hp, depD_eq_zero_of_zero prim n ω s t ν m' (by omega), mul_zero]
      rw [e1, sum_low_succ K]
      have hz : ∑ ν ∈ levProfiles P.r K,
          ((ν m : ℝ) - if m = m' then 1 else 0) * depD prim n ω s t ν m' = 0 := by
        apply Finset.sum_eq_zero
        intro ν hν
        rw [depD_eq_zero_of_supp hsupp ht ν (by rw [mem_levProfiles.mp hν]; omega), mul_zero]
      rw [hz]
      simp only [sub_mul, Finset.sum_sub_distrib]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun m' _ => hm' m'), Finset.sum_neg_distrib, Finset.sum_ite_eq]
    simp
  -- transitions
  have hP : ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * transBar prim n ω s t ν =
      ∑ m' : Fin P.r, ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
        ∑ ν ∈ lowProfiles P.r K, transP prim n ω s t ν m' := by
    rw [sum_transBar]
    apply Finset.sum_congr rfl
    intro m' _
    by_cases hm : m'.val + 1 < P.r
    · rw [dif_pos hm]
      have hne : m' ≠ ⟨m'.val + 1, hm⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hiff : (m = ⟨m'.val + 1, hm⟩) ↔ m.val = m'.val + 1 := by
        rw [Fin.ext_iff]
      have e1 : ∑ ν ∈ (lowProfiles P.r K).filter (fun ν => 0 < ν m'),
          ((Function.update (Function.update ν ⟨m'.val + 1, hm⟩ (ν ⟨m'.val + 1, hm⟩ + 1)) m'
            (ν m' - 1) m : ℕ) : ℝ) * transP prim n ω s t ν m' =
          ∑ ν ∈ lowProfiles P.r K, ((ν m : ℝ) + (if m.val = m'.val + 1 then 1 else 0) -
            (if m = m' then 1 else 0)) * transP prim n ω s t ν m' := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro ν _
        by_cases hp : 0 < ν m'
        · rw [if_pos hp, w_update_swap ν m m' ⟨m'.val + 1, hm⟩ hne hp]
          simp only [hiff]
        · rw [if_neg hp, transP_eq_zero_of_zero prim n ω s t ν m' (by omega), mul_zero]
      rw [e1, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν _
      ring
    · rw [dif_neg hm]
      have hlast : m'.val + 1 = P.r := by have := m'.isLt; omega
      have hz : ∀ ν, transP prim n ω s t ν m' = 0 := fun ν => transP_last t ν m' hlast
      simp [hz]
  rw [heq, hA, hD, hP]
  ring

end Path

end UnknownLoads.Coxian

-- ===== G_P17c =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

/-- (24b) along a `ϱ`-convergent subsequence: `𝒫_k(t, ν, m) → ∫_0^t p_m μ_m ν(m) s(τ, ν) dτ`. -/
lemma trans_limit (sys : System P Ω μP) {ω : Ω} {T : ℝ}
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (hc : ∀ (ν : Profile P.r) (i : Fin P.r) (j : Fin 2),
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ((sys.N (ν, i.succ, j)).count ((n : ℝ) * t) ω : ℝ) / n)
        (fun t => t) atTop (Set.Icc 0 (P.μ i * (ν i : ℝ) * T)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {sL : ℝ → Profile P.r → ℝ}
    (ha : RhoConverges (fun k => sys.s (φ k) ω) sL T)
    (hcont : ∀ ν, ContinuousOn (fun t => sL t ν) (Set.Icc 0 T))
    (ν : Profile P.r) (m : Fin P.r) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun k => sys.Ptr (φ k) ω t ν m) atTop
      (𝓝 (∫ τ in (0 : ℝ)..t, P.p m * P.μ m * (ν m : ℝ) * sL τ ν)) := by
  set c : ℝ := P.p m * P.μ m * (ν m : ℝ) with hcdef
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (p_nonneg P m) (P.μ_pos m).le)
    (Nat.cast_nonneg _)
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hφ1 : ∀ᶠ k in atTop, 1 ≤ φ k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact le_trans hk (hφ.id_le k)
  set x : ℕ → ℝ := fun k => ∫ τ in (0 : ℝ)..t, c * sys.s (φ k) ω τ ν with hxdef
  set I : ℝ := ∫ τ in (0 : ℝ)..t, c * sL τ ν with hIdef
  have hLint : IntervalIntegrable (fun τ => c * sL τ ν) volume 0 t :=
    (intervalIntegrable_of_contOn (hcont ν) le_rfl ht.1 hT ht.2).const_mul c
  have hx : Tendsto x atTop (𝓝 I) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hu := Metric.tendstoUniformlyOn_iff.mp (ha ν) (ε / (c * T + 1)) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.and hφ1)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hk1, hk2⟩ := hN k hk
    have h := hsol (φ k) hk2
    have hkint : IntervalIntegrable (fun τ => c * sys.s (φ k) ω τ ν) volume 0 t :=
      (intervalIntegrable_cadlag (h.2.2.1 ν) (M := 1) (fun τ hτ => by
        rw [abs_le]; constructor <;> linarith [((h.1 τ hτ).1 ν).1, ((h.1 τ hτ).1 ν).2])
        0 t le_rfl ht.1).const_mul c
    rw [Real.dist_eq]
    simp only [hxdef, hIdef]
    rw [← intervalIntegral.integral_sub hkint hLint]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun τ => c * sys.s (φ k) ω τ ν - c * sL τ ν) (C := c * (ε / (c * T + 1))) (by
        intro y hy
        rw [Set.uIoc_of_le ht.1] at hy
        have hyT : y ∈ Set.Icc 0 T := ⟨hy.1.le, le_trans hy.2 ht.2⟩
        have := hk1 y hyT
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs, show c * sys.s (φ k) ω y ν - c * sL y ν =
          c * -(sL y ν - sys.s (φ k) ω y ν) by ring, abs_mul, abs_neg, abs_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left this.le hc0)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hb
    calc |∫ τ in (0 : ℝ)..t, (c * sys.s (φ k) ω τ ν - c * sL τ ν)|
        ≤ c * (ε / (c * T + 1)) * t := hb
      _ ≤ c * (ε / (c * T + 1)) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = ε * (c * T / (c * T + 1)) := by ring
      _ < ε * 1 := by
          apply mul_lt_mul_of_pos_left _ hε
          rw [div_lt_one (by positivity)]; linarith
      _ = ε := mul_one ε
  -- the inner clocks stay in `[0, μ_m ν(m) T]`
  obtain ⟨hcl1, -⟩ := clock_bounds sys hsol ν m (T := T) (p_nonneg P m) (p_le_one P m)
  have hxin : ∀ᶠ k in atTop, x k ∈ Set.Icc 0 (P.μ m * (ν m : ℝ) * T) := by
    filter_upwards [hφ.tendsto_atTop.eventually hcl1] with k hk
    exact hk t ht
  have hF : TendstoUniformlyOn
      (fun (k : ℕ) (y : ℝ) => ((sys.N (ν, m.succ, 0)).count ((φ k : ℝ) * y) ω : ℝ) / (φ k))
      (fun y => y) atTop (Set.Icc 0 (P.μ m * (ν m : ℝ) * T)) :=
    fun u hu => hφ.tendsto_atTop.eventually (hc ν m 0 u hu)
  have hlim := hF.tendsto_comp continuousWithinAt_id
    (tendsto_nhdsWithin_iff.mpr ⟨hx, hxin⟩)
  apply hlim.congr
  intro k
  simp only [System.Ptr, transP, hxdef, one_div_mul_eq_div]
  rfl


lemma tuo_of_subseq {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      TendstoUniformlyOn (fun k => F (φ (ψ k))) f atTop S) :
    TendstoUniformlyOn F f atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hne
  obtain ⟨ψ, hψ, hconv⟩ := h φ hφ
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  obtain ⟨k, hk⟩ := (hconv ε hε).exists
  exact hφP (ψ k) hk

lemma tuo_const_mul {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ} (c : ℝ)
    (h : TendstoUniformlyOn G g atTop S) :
    TendstoUniformlyOn (fun n t => c * G n t) (fun t => c * g t) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h (ε / (|c| + 1)) (by positivity)] with n hn x hx
  have := hn x hx
  rw [Real.dist_eq] at this ⊢
  rw [show c * g x - c * G n x = c * (g x - G n x) by ring, abs_mul]
  calc |c| * |g x - G n x| ≤ |c| * (ε / (|c| + 1)) :=
        mul_le_mul_of_nonneg_left this.le (abs_nonneg c)
    _ < ε := by
        rw [show |c| * (ε / (|c| + 1)) = ε * (|c| / (|c| + 1)) by ring]
        have : |c| / (|c| + 1) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith

section MatrixExp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `G_m' = (Q G)_m`. -/
lemma Gsurv_hasDerivAt (P : Params) (m : Fin P.r) (t : ℝ) :
    HasDerivAt (fun u => Gsurv P m u) (∑ k, subGenerator P m k * Gsurv P k t) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (subGenerator P) t
  have hL : HasDerivAt (fun u => (NormedSpace.exp (u • subGenerator P)).mulVec (fun _ => (1:ℝ)) m)
      ((subGenerator P * NormedSpace.exp (t • subGenerator P)).mulVec (fun _ => (1:ℝ)) m) t := by
    let L : Matrix (Fin P.r) (Fin P.r) ℝ →L[ℝ] ℝ :=
      { toFun := fun A => A.mulVec (fun _ => (1:ℝ)) m
        map_add' := by intro A B; simp [Matrix.add_mulVec]
        map_smul' := by intro c A; simp [Matrix.smul_mulVec]
        cont := by
          simp only [Matrix.mulVec, dotProduct]
          fun_prop }
    exact L.hasFDerivAt.comp_hasDerivAt t h
  unfold Gsurv
  convert hL using 1
  rw [← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct]

end MatrixExp

lemma Gsurv_zero (P : Params) (m : Fin P.r) : Gsurv P m 0 = 1 := by
  simp [Gsurv]

lemma Gsurv_continuous (P : Params) (m : Fin P.r) : Continuous (Gsurv P m) :=
  continuous_iff_continuousAt.2 (fun t => (Gsurv_hasDerivAt P m t).continuousAt)

/-- Duality: if `U' = λ e₁ + Qᵀ U` on `(0, t)`, then `Σ_m U^m(t) = Σ_m U^m(0) G_m(t) +
∫_0^t λ G_1(t - τ) dτ`. -/
lemma duality (P : Params) (U : Fin P.r → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hcont : ∀ m, ContinuousOn (U m) (Set.Icc 0 t))
    (hder : ∀ m, ∀ x ∈ Set.Ioo 0 t, HasDerivAt (U m)
      ((if m = firstPhase P then P.lam else 0) + ∑ m', subGenerator P m' m * U m' x) x) :
    ∑ m, U m t = ∑ m, U m 0 * Gsurv P m t +
      ∫ τ in (0 : ℝ)..t, P.lam * Gsurv P (firstPhase P) (t - τ) := by
  have hG : ∀ m y, HasDerivAt (fun τ => Gsurv P m (t - τ))
      (-(∑ k, subGenerator P m k * Gsurv P k (t - y))) y := by
    intro m y
    exact ((Gsurv_hasDerivAt P m (t - y)).comp y ((hasDerivAt_id' y).const_sub t)).congr_deriv
      (by ring)
  have hΦ : ∀ x ∈ Set.Ioo 0 t, HasDerivAt (fun τ => ∑ m, U m τ * Gsurv P m (t - τ))
      (P.lam * Gsurv P (firstPhase P) (t - x)) x := by
    intro x hx
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun m _ => (hder m x hx).mul (hG m x))
    apply hsum.congr_deriv
    have e1 : ∑ m : Fin P.r, (if m = firstPhase P then P.lam else 0) * Gsurv P m (t - x) =
        P.lam * Gsurv P (firstPhase P) (t - x) := by
      simp [ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]
    have e2 : ∑ m : Fin P.r, (∑ m', subGenerator P m' m * U m' x) * Gsurv P m (t - x) =
        ∑ m : Fin P.r, U m x * ∑ k, subGenerator P m k * Gsurv P k (t - x) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp only [add_mul, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [e1, e2]
    ring
  have hGc : ∀ m, Continuous (fun τ => Gsurv P m (t - τ)) :=
    fun m => (Gsurv_continuous P m).comp (continuous_const.sub continuous_id)
  have hcontΦ : ContinuousOn (fun τ => ∑ m, U m τ * Gsurv P m (t - τ)) (Set.Icc 0 t) :=
    continuousOn_finsetSum _ (fun m _ => (hcont m).mul (hGc m).continuousOn)
  have hint : IntervalIntegrable (fun x => P.lam * Gsurv P (firstPhase P) (t - x)) volume 0 t :=
    (continuous_const.mul (hGc _)).intervalIntegrable 0 t
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcontΦ hΦ hint
  simp only [sub_self, Gsurv_zero, mul_one, sub_zero] at key
  linarith

end UnknownLoads.Coxian

-- ===== G_P17d =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

lemma subGenerator_sum (P : Params) (U : Fin P.r → ℝ) (m : Fin P.r) :
    ∑ m', subGenerator P m' m * U m' =
      ∑ m' : Fin P.r, ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
        (P.p m' * P.μ m' * U m') - (1 - P.p m) * P.μ m * U m := by
  have e : ∀ m' : Fin P.r, subGenerator P m' m * U m' =
      ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
        (P.p m' * P.μ m' * U m') + (if m = m' then -((1 - P.p m') * P.μ m' * U m') else 0) := by
    intro m'
    unfold subGenerator
    by_cases h : m = m'
    · subst h; simp; ring
    · have h' : ¬ (m' = m) := fun h'' => h h''.symm
      simp only [if_neg h, if_neg h']
      split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun m' _ => e m'), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

theorem prop17_main {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (sys : System P Ω μP) (T : ℝ) (BT : ℕ) (ω : Ω) (hω : IsNicePath sys T BT ω) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => uMass (sys.s n ω t)) (fluidU P sys.sLim) atTop
      (Set.Icc 0 T) := by
  obtain ⟨hsol, hP14, ⟨nT, hnT⟩, hs0, harr, hc⟩ := hω
  rcases lt_or_ge T 0 with hTneg | hT
  · rw [Set.Icc_eq_empty (by linarith)]; exact tendstoUniformlyOn_empty
  have hsuppn : ∀ n, nT ≤ n → 1 ≤ n → ∀ t ∈ Set.Icc 0 T, ∀ ν, BT + 1 ≤ total ν →
      sys.s n ω t ν = 0 := by
    intro n hn hn1 t ht ν hν
    exact eq_zero_of_qOf_eq_zero ((hsol n hn1).1 t ht.1) (hnT n hn t ht).1 ν hν
  apply tuo_of_subseq
  intro φ hφ
  obtain ⟨ψ, hψ, g, hg⟩ := hP14.2.2.2.1 φ hφ
  refine ⟨ψ, hψ, ?_⟩
  set θ : ℕ → ℕ := fun k => φ (ψ k) with hθdef
  have hθ : StrictMono θ := hφ.comp hψ
  have hg' : RhoConverges (fun k => sys.s (θ k) ω) g T := hg
  have hθT : ∀ᶠ k in atTop, nT ≤ θ k ∧ 1 ≤ θ k := by
    filter_upwards [eventually_ge_atTop (nT + 1)] with k hk
    have : k ≤ θ k := hθ.id_le k
    constructor <;> omega
  have hlipν : ∀ ν, ∃ K : NNReal, LipschitzOnWith K (fun t => g t ν) (Set.Icc 0 T) :=
    hP14.2.2.2.2 θ hθ g hg'
  have hcont : ∀ ν, ContinuousOn (fun t => g t ν) (Set.Icc 0 T) :=
    fun ν => (hlipν ν).choose_spec.continuousOn
  have hgsupp : ∀ t ∈ Set.Icc 0 T, ∀ ν, BT + 1 ≤ total ν → g t ν = 0 := by
    intro t ht ν hν
    have hlim := (hg' ν).tendsto_at ht
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
      (hθT.mono fun k hk => (hsuppn _ hk.1 hk.2 t ht ν hν).symm))
  have hg0 : ∀ ν, g 0 ν = sys.sLim ν := by
    intro ν
    have hlim := (hg' ν).tendsto_at (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl, hT⟩)
    have hlim2 : Tendsto (fun k => sys.s (θ k) ω 0 ν) atTop (𝓝 (sys.sLim ν)) := by
      apply ((hs0 ν).comp hθ.tendsto_atTop).congr'
      filter_upwards [hθT] with k hk
      exact (solves_at_zero (hsol _ hk.2) ν).symm
    exact tendsto_nhds_unique hlim hlim2
  set K := BT + 2 with hKdef
  set U : Fin P.r → ℝ → ℝ := fun m t => ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * g t ν with hUdef
  have hUc : ∀ m, ContinuousOn (U m) (Set.Icc 0 T) :=
    fun m => continuousOn_finsetSum _ (fun ν _ => continuousOn_const.mul (hcont ν))
  set R : Fin P.r → ℝ → ℝ := fun m τ => ∑ m', subGenerator P m' m * U m' τ with hRdef
  have hRc : ∀ m, ContinuousOn (R m) (Set.Icc 0 T) :=
    fun m => continuousOn_finsetSum _ (fun m' _ => continuousOn_const.mul (hUc m'))
  -- initial values
  have hU0 : ∀ m, U m 0 = phaseMass0 P sys.sLim m := by
    intro m
    simp only [hUdef, phaseMass0]
    rw [tsum_eq_sum (s := lowProfiles P.r K) (fun ν hν => by
      rw [mem_lowProfiles] at hν
      rw [← hg0, hgsupp 0 ⟨le_rfl, hT⟩ ν (by omega), mul_zero])]
    apply Finset.sum_congr rfl
    intro ν _
    rw [hg0]
  -- the integral equations
  have hinteq : ∀ m, ∀ t ∈ Set.Icc 0 T,
      U m t = U m 0 + (if m = firstPhase P then P.lam else 0) * t + ∫ τ in (0 : ℝ)..t, R m τ := by
    intro m t ht
    have hii : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 T) → IntervalIntegrable f volume 0 t :=
      fun f hf => intervalIntegrable_of_contOn hf le_rfl ht.1 hT ht.2
    have hEv : ∀ᶠ k in atTop, ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * sys.s (θ k) ω t ν =
        ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * sys.s0 (θ k) ω ν +
        (if m = firstPhase P then (arrivalCount sys.toPrimitives (θ k) ω t : ℝ) / (θ k) else 0) +
        ∑ m' : Fin P.r, ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
          ∑ ν ∈ lowProfiles P.r K, sys.Ptr (θ k) ω t ν m' -
        ∑ ν ∈ lowProfiles P.r K, sys.D (θ k) ω t ν m := by
      filter_upwards [hθT] with k hk
      exact phase_identity hk.2 (hsol _ hk.2) (hsuppn _ hk.1 hk.2) ht m
    have L1 : Tendsto (fun k => ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * sys.s (θ k) ω t ν) atTop
        (𝓝 (U m t)) :=
      tendsto_finsetSum _ (fun ν _ => ((hg' ν).tendsto_at ht).const_mul _)
    have L2 : Tendsto (fun k => ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * sys.s0 (θ k) ω ν) atTop
        (𝓝 (U m 0)) := by
      apply tendsto_finsetSum
      intro ν _
      rw [hg0]
      exact ((hs0 ν).comp hθ.tendsto_atTop).const_mul _
    have L3 : Tendsto (fun k => (if m = firstPhase P then
        (arrivalCount sys.toPrimitives (θ k) ω t : ℝ) / (θ k) else 0)) atTop
        (𝓝 (if m = firstPhase P then P.lam * t else 0)) := by
      split_ifs
      · exact (harr.tendsto_at ht).comp hθ.tendsto_atTop
      · exact tendsto_const_nhds
    have L4 : ∀ m' : Fin P.r, Tendsto (fun k => ∑ ν ∈ lowProfiles P.r K, sys.Ptr (θ k) ω t ν m')
        atTop (𝓝 (∑ ν ∈ lowProfiles P.r K,
          ∫ τ in (0 : ℝ)..t, P.p m' * P.μ m' * (ν m' : ℝ) * g τ ν)) :=
      fun m' => tendsto_finsetSum _ (fun ν _ => trans_limit sys hsol hc hθ hg' hcont ν m' ht)
    have L5 : Tendsto (fun k => ∑ ν ∈ lowProfiles P.r K, sys.D (θ k) ω t ν m)
        atTop (𝓝 (∑ ν ∈ lowProfiles P.r K,
          ∫ τ in (0 : ℝ)..t, (1 - P.p m) * P.μ m * (ν m : ℝ) * g τ ν)) :=
      tendsto_finsetSum _ (fun ν _ => dep_limit sys hsol hc hθ hg' hcont ν m ht)
    have Lall := ((L2.add L3).add (tendsto_finsetSum Finset.univ
      (fun m' _ => (L4 m').const_mul (((if m.val = m'.val + 1 then 1 else 0) -
        (if m = m' then 1 else 0)))))).sub L5
    have huniq := tendsto_nhds_unique L1 (Lall.congr' (hEv.mono fun k h => h.symm))
    -- convert the sums of integrals
    have hconvP : ∀ m' : Fin P.r, ∑ ν ∈ lowProfiles P.r K,
        ∫ τ in (0 : ℝ)..t, P.p m' * P.μ m' * (ν m' : ℝ) * g τ ν =
        ∫ τ in (0 : ℝ)..t, P.p m' * P.μ m' * U m' τ := by
      intro m'
      calc ∑ ν ∈ lowProfiles P.r K, ∫ τ in (0 : ℝ)..t, P.p m' * P.μ m' * (ν m' : ℝ) * g τ ν
          = ∫ τ in (0 : ℝ)..t, ∑ ν ∈ lowProfiles P.r K, P.p m' * P.μ m' * (ν m' : ℝ) * g τ ν :=
            (intervalIntegral.integral_finsetSum (fun ν _ => hii _
              (continuousOn_const.mul (hcont ν)))).symm
        _ = _ := by
            apply intervalIntegral.integral_congr
            intro τ _
            simp only [hUdef, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ν _
            ring
    have hconvD : ∑ ν ∈ lowProfiles P.r K,
        ∫ τ in (0 : ℝ)..t, (1 - P.p m) * P.μ m * (ν m : ℝ) * g τ ν =
        ∫ τ in (0 : ℝ)..t, (1 - P.p m) * P.μ m * U m τ := by
      calc ∑ ν ∈ lowProfiles P.r K, ∫ τ in (0 : ℝ)..t, (1 - P.p m) * P.μ m * (ν m : ℝ) * g τ ν
          = ∫ τ in (0 : ℝ)..t, ∑ ν ∈ lowProfiles P.r K, (1 - P.p m) * P.μ m * (ν m : ℝ) * g τ ν :=
            (intervalIntegral.integral_finsetSum (fun ν _ => hii _
              (continuousOn_const.mul (hcont ν)))).symm
        _ = _ := by
            apply intervalIntegral.integral_congr
            intro τ _
            simp only [hUdef, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ν _
            ring
    have hRint : ∫ τ in (0 : ℝ)..t, R m τ =
        ∑ m' : Fin P.r, ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
          (∫ τ in (0 : ℝ)..t, P.p m' * P.μ m' * U m' τ) -
        ∫ τ in (0 : ℝ)..t, (1 - P.p m) * P.μ m * U m τ := by
      have e : ∀ τ, R m τ = ∑ m' : Fin P.r,
          ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
            (P.p m' * P.μ m' * U m' τ) - (1 - P.p m) * P.μ m * U m τ :=
        fun τ => subGenerator_sum P (fun m' => U m' τ) m
      rw [intervalIntegral.integral_congr (g := fun τ => ∑ m' : Fin P.r,
          ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
            (P.p m' * P.μ m' * U m' τ) - (1 - P.p m) * P.μ m * U m τ) (fun τ _ => e τ)]
      have h3 : ∀ m' ∈ (Finset.univ : Finset (Fin P.r)), IntervalIntegrable (fun τ =>
          ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
            (P.p m' * P.μ m' * U m' τ)) volume 0 t :=
        fun m' _ => hii _ (continuousOn_const.mul (continuousOn_const.mul (hUc m')))
      have h1 : IntervalIntegrable (fun τ => ∑ m' : Fin P.r,
          ((if m.val = m'.val + 1 then 1 else 0) - (if m = m' then 1 else 0)) *
            (P.p m' * P.μ m' * U m' τ)) volume 0 t :=
        hii _ (continuousOn_finsetSum _ (fun m' _ =>
          continuousOn_const.mul (continuousOn_const.mul (hUc m'))))
      have h2 : IntervalIntegrable (fun τ => (1 - P.p m) * P.μ m * U m τ) volume 0 t :=
        hii _ (continuousOn_const.mul (hUc m))
      have hcm : ∀ m' : Fin P.r, ∫ τ in (0 : ℝ)..t, P.p m' * P.μ m' * U m' τ =
          P.p m' * P.μ m' * ∫ τ in (0 : ℝ)..t, U m' τ :=
        fun m' => intervalIntegral.integral_const_mul _ _
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_finsetSum h3]
      refine congrArg (fun z : ℝ => z - ∫ τ in (0 : ℝ)..t, (1 - P.p m) * P.μ m * U m τ) ?_
      apply Finset.sum_congr rfl
      intro m' _
      exact intervalIntegral.integral_const_mul _ _
    rw [huniq, hRint, hconvD]
    simp only [hconvP]
    split_ifs <;> ring
  -- derivatives
  have hder : ∀ m, ∀ x ∈ Set.Ioo 0 T, HasDerivAt (U m)
      ((if m = firstPhase P then P.lam else 0) + ∑ m', subGenerator P m' m * U m' x) x := by
    intro m x hx
    have hRi : IntervalIntegrable (R m) volume 0 x :=
      intervalIntegrable_of_contOn (hRc m) le_rfl hx.1.le hT hx.2.le
    have hmeas : StronglyMeasurableAtFilter (R m) (𝓝 x) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo ((hRc m).mono Set.Ioo_subset_Icc_self) x hx
    have hca : ContinuousAt (R m) x := (hRc m).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hV : HasDerivAt (fun y => U m 0 + (if m = firstPhase P then P.lam else 0) * y +
        ∫ τ in (0 : ℝ)..y, R m τ) ((if m = firstPhase P then P.lam else 0) * 1 + R m x) x :=
      (((hasDerivAt_id' x).const_mul _).const_add _).add
        (intervalIntegral.integral_hasDerivAt_right hRi hmeas hca)
    apply (hV.congr_of_eventuallyEq _).congr_deriv (by simp [hRdef])
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hinteq m y ⟨hy.1.le, hy.2.le⟩
  -- identification with the fluid function
  have hkey : ∀ t ∈ Set.Icc 0 T, ∑ m, U m t = fluidU P sys.sLim t := by
    intro t ht
    rw [duality P U ht.1 (fun m => (hUc m).mono (Set.Icc_subset_Icc le_rfl ht.2))
      (fun m x hx => hder m x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)]
    unfold fluidU
    simp only [hU0]
  -- uniform convergence
  have hUconv : TendstoUniformlyOn
      (fun k t => ∑ m : Fin P.r, ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * sys.s (θ k) ω t ν)
      (fun t => ∑ m, U m t) atTop (Set.Icc 0 T) :=
    tuo_sum _ (fun m _ => tuo_sum _ (fun ν _ => tuo_const_mul _ (hg' ν)))
  have heqk : ∀ᶠ k in atTop, Set.EqOn
      (fun t => ∑ m : Fin P.r, ∑ ν ∈ lowProfiles P.r K, (ν m : ℝ) * sys.s (θ k) ω t ν)
      (fun t => uMass (sys.s (θ k) ω t)) (Set.Icc 0 T) := by
    filter_upwards [hθT] with k hk t ht
    simp only
    rw [uMass_eq_total_sum ((hsol _ hk.2).1 t ht.1) (K := BT + 1)
      (fun ν hν => hsuppn _ hk.1 hk.2 t ht ν (by omega)), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ν _
    unfold total
    push_cast
    rw [Finset.sum_mul]
  exact (hUconv.congr heqk).congr_right hkey

end UnknownLoads.Coxian

open MeasureTheory Filter Topology
open UnknownLoads.Coxian

theorem solution {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (sys : System P Ω μP) (T : ℝ) (BT : ℕ) (ω : Ω) (hω : IsNicePath sys T BT ω) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => uMass (sys.s n ω t)) (fluidU P sys.sLim) atTop
      (Set.Icc 0 T) :=
  prop17_main sys T BT ω hω
