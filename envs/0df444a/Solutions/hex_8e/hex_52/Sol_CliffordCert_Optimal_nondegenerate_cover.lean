-- Prove2me | solution 1 for CliffordCert.Optimal.nondegenerate_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:45.768551+00:00
-- url     : https://prove2.me/submissions/6ef2dde8-46ac-4ef0-be15-f063d2c04ee1

import Theorems.hex_1b.hex_19.Thm_CliffordCert_Optimal_UB_good_cover_exists
import Theorems.hex_03.hex_3b.Thm_CliffordCert_Optimal_expected_radical_size
import Theorems.hex_23.hex_3f.Thm_CliffordCert_Optimal_radical_repair
set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal ENat
namespace CliffordCert.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq
lemma nc_transitive {N : ℕ} (U U' : Submodule F₂ (Binary N))
    (h : Module.finrank F₂ U = Module.finrank F₂ U') :
    ∃ g : Coordinates N, U.map g.toLinearMap = U' := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl U'
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_add_eq_of_isCompl hC'
  have hCC : Module.finrank F₂ C = Module.finrank F₂ C' := by omega
  let e1 : U ≃ₗ[F₂] U' := LinearEquiv.ofFinrankEq _ _ h
  let e2 : C ≃ₗ[F₂] C' := LinearEquiv.ofFinrankEq _ _ hCC
  let g : Coordinates N :=
    ((Submodule.prodEquivOfIsCompl U C hC).symm.trans (e1.prodCongr e2)).trans
      (Submodule.prodEquivOfIsCompl U' C' hC')
  refine ⟨g, ?_⟩
  have key : ∀ u : U, g u = (e1 u : Binary N) := by
    intro u
    simp [g, Submodule.prodEquivOfIsCompl_symm_apply_left]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have := key ⟨x, hx⟩
    simp only [LinearEquiv.coe_coe] at this ⊢
    rw [this]; exact (e1 ⟨x, hx⟩).2
  · intro y hy
    refine ⟨(e1.symm ⟨y, hy⟩ : Binary N), (e1.symm ⟨y, hy⟩).2, ?_⟩
    have := key (e1.symm ⟨y, hy⟩)
    simp only [LinearEquiv.coe_coe] at this ⊢
    rw [this]; simp
lemma nc_map_trans {N : ℕ} (U : Submodule F₂ (Binary N)) (g h : Coordinates N) :
    (U.map g.toLinearMap).map h.toLinearMap = U.map (g.trans h).toLinearMap := by
  rw [← Submodule.map_comp]; rfl
lemma nc_mem_grass {N k : ℕ} (W : Submodule F₂ (Binary N)) :
    W ∈ grassmannian N k ↔ Module.finrank F₂ W = k := by
  simp [grassmannian]
lemma nc_sum_const {N : ℕ} (φ : Submodule F₂ (Binary N) → ℝ) (U U' : Submodule F₂ (Binary N))
    (h : Module.finrank F₂ U = Module.finrank F₂ U') :
    ∑ g : Coordinates N, φ (U'.map g.toLinearMap) = ∑ g : Coordinates N, φ (U.map g.toLinearMap) := by
  obtain ⟨h0, rfl⟩ := nc_transitive U U' h
  simp_rw [nc_map_trans]
  exact Fintype.sum_equiv (Equiv.mk (fun g => h0.trans g) (fun g => h0.symm.trans g)
    (fun g => by ext; simp) (fun g => by ext; simp)) _ _ (fun _ => rfl)
lemma nc_average {N k : ℕ} (φ : Submodule F₂ (Binary N) → ℝ) (U : Submodule F₂ (Binary N))
    (hU : Module.finrank F₂ U = k) :
    (∑ g : Coordinates N, φ (U.map g.toLinearMap)) * ((grassmannian N k).card : ℝ) =
      (Fintype.card (Coordinates N) : ℝ) * ∑ W ∈ grassmannian N k, φ W := by
  have hconst : ∀ W ∈ grassmannian N k,
      ∑ g : Coordinates N, φ (W.map g.toLinearMap) = ∑ g : Coordinates N, φ (U.map g.toLinearMap) := by
    intro W hW
    rw [nc_mem_grass] at hW
    exact nc_sum_const φ U W (by rw [hU, hW])
  have hA : ∑ W ∈ grassmannian N k, ∑ g : Coordinates N, φ (W.map g.toLinearMap) =
      ((grassmannian N k).card : ℝ) * ∑ g : Coordinates N, φ (U.map g.toLinearMap) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ W ∈ grassmannian N k, ∑ g : Coordinates N, φ (W.map g.toLinearMap) =
      (Fintype.card (Coordinates N) : ℝ) * ∑ W ∈ grassmannian N k, φ W := by
    rw [Finset.sum_comm]
    have : ∀ g : Coordinates N, ∑ W ∈ grassmannian N k, φ (W.map g.toLinearMap) =
        ∑ W ∈ grassmannian N k, φ W := by
      intro g
      apply Finset.sum_nbij' (fun W => W.map g.toLinearMap) (fun W => W.map g.symm.toLinearMap)
      · intro W hW
        simp only [Finset.mem_coe, nc_mem_grass] at hW ⊢
        rw [LinearEquiv.finrank_map_eq]; exact hW
      · intro W hW
        simp only [Finset.mem_coe, nc_mem_grass] at hW ⊢
        rw [LinearEquiv.finrank_map_eq]; exact hW
      · intro W _
        simp only [nc_map_trans]
        have : g.trans g.symm = LinearEquiv.refl F₂ (Binary N) := by ext; simp
        rw [this]; simp
      · intro W _
        simp only [nc_map_trans]
        have : g.symm.trans g = LinearEquiv.refl F₂ (Binary N) := by ext; simp
        rw [this]; simp
      · intro W _; rfl
    rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, ← hA, hB]
lemma nc_card_rad {N : ℕ} (B : Form N) (W : Submodule F₂ (Binary N)) :
    (Nat.card (radical B W) : ℝ) = 2 ^ Module.finrank F₂ (radical B W) := by
  letI := Fintype.ofFinite (radical B W)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F₂)]
  simp [ZMod.card]
lemma nc_per_member {N : ℕ} (B : Form N) (hB : IsSymplectic B) (k : ℕ) (hk : Even k)
    (hk2 : 2 ≤ k) (hkN : k ≤ N) (U : Submodule F₂ (Binary N)) (hUk : Module.finrank F₂ U = k) :
    ∑ g : Coordinates N, (repairCost (Module.finrank F₂ (radical B (U.map g.toLinearMap))) : ℝ) ≤
      7 / 3 * (Fintype.card (Coordinates N) : ℝ) := by
  obtain ⟨hne, -, hE⟩ := expected_radical_size B hB (by omega) k (by omega) hkN
  set G := Fintype.card (Coordinates N) with hG
  have hGpos : 0 < G := Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl _ _⟩
  let ψ : Submodule F₂ (Binary N) → ℝ := fun V => (Nat.card (radical B V) : ℝ)
  have hcardpos : (0 : ℝ) < (grassmannian N k).card := by exact_mod_cast hne.card_pos
  have havg := nc_average ψ U hUk
  have hsumψ : ∑ g : Coordinates N, ψ (U.map g.toLinearMap) = G * expectedRadical B k := by
    unfold expectedRadical
    field_simp
    linarith [havg]
  have hb : ∀ g : Coordinates N, (repairCost (Module.finrank F₂ (radical B (U.map g.toLinearMap))) : ℝ)
      ≤ (2 * ψ (U.map g.toLinearMap) + 1) / 3 := by
    intro g
    have hfr : Module.finrank F₂ (U.map g.toLinearMap) = k := by
      rw [LinearEquiv.finrank_map_eq]; exact hUk
    obtain ⟨-, -, -, h4⟩ := radical_repair B hB (U.map g.toLinearMap) (hfr ▸ hk)
    simp only [ψ]; rw [nc_card_rad]; exact h4
  calc _ ≤ ∑ g : Coordinates N, (2 * ψ (U.map g.toLinearMap) + 1) / 3 :=
        Finset.sum_le_sum (fun g _ => hb g)
    _ = (2 * (G * expectedRadical B k) + G) / 3 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsumψ]; simp [hG]
    _ ≤ 7 / 3 * G := by
        have : (0 : ℝ) < G := by exact_mod_cast hGpos
        nlinarith
lemma nc_total {N : ℕ} (B : Form N) (hB : IsSymplectic B) (k : ℕ) (hk : Even k)
    (hk2 : 2 ≤ k) (hkN : k ≤ N) (W : List (Submodule F₂ (Binary N)))
    (hW : ∀ U ∈ W, Module.finrank F₂ U = k) :
    ∑ g : Coordinates N, (totalRepairCost B W g : ℝ) ≤
      7 / 3 * (Fintype.card (Coordinates N) : ℝ) * W.length := by
  induction W with
  | nil => simp [totalRepairCost]
  | cons U rest ih =>
    have h1 := nc_per_member B hB k hk hk2 hkN U (hW U List.mem_cons_self)
    have h2 := ih (fun V hV => hW V (List.mem_cons_of_mem _ hV))
    have : ∀ g, (totalRepairCost B (U :: rest) g : ℝ) =
        (repairCost (Module.finrank F₂ (radical B (U.map g.toLinearMap))) : ℝ) +
          totalRepairCost B rest g := by
      intro g; simp [totalRepairCost]
    simp only [this, Finset.sum_add_distrib, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith
lemma nc_rejected {N : ℕ} (B : Form N) (hB : IsSymplectic B) (k : ℕ) (hk : Even k)
    (hk2 : 2 ≤ k) (hkN : k ≤ N) (W : List (Submodule F₂ (Binary N)))
    (hW : ∀ U ∈ W, Module.finrank F₂ U = k) :
    ((Finset.univ.filter fun g : Coordinates N => ¬ coordinateCheck B W g).card : ℝ) ≤
      7 / 9 * (Fintype.card (Coordinates N) : ℝ) := by
  set R := Finset.univ.filter fun g : Coordinates N => ¬ coordinateCheck B W g
  have htot := nc_total B hB k hk hk2 hkN W hW
  have hG : (0 : ℝ) ≤ Fintype.card (Coordinates N) := by positivity
  rcases Nat.eq_zero_or_pos W.length with h0 | hpos
  · have : R = ∅ := by
      apply Finset.filter_false_of_mem
      intro g _
      simp only [coordinateCheck, h0, mul_zero, not_not, nonpos_iff_eq_zero]
      have : W = [] := List.length_eq_zero_iff.mp h0
      subst this; simp [totalRepairCost]
    rw [this]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · have hlow : (R.card : ℝ) * (3 * W.length) ≤ ∑ g : Coordinates N, (totalRepairCost B W g : ℝ) := by
      calc (R.card : ℝ) * (3 * W.length) = ∑ g ∈ R, (3 * W.length : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ g ∈ R, (totalRepairCost B W g : ℝ) := by
            apply Finset.sum_le_sum
            intro g hg
            simp only [R, Finset.mem_filter, coordinateCheck, not_le] at hg
            exact_mod_cast hg.2.le
        _ ≤ ∑ g : Coordinates N, (totalRepairCost B W g : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    have hL : (0 : ℝ) < W.length := by exact_mod_cast hpos
    nlinarith
lemma nc_mapM {N : ℕ} (B : Form N) (hB : IsSymplectic B) (k : ℕ) (hk : Even k) :
    ∀ W' : List (Submodule F₂ (Binary N)), (∀ U ∈ W', Module.finrank F₂ U = k) →
      ∃ Ss : List (List (Submodule F₂ (Binary N))),
        W'.mapM (fun U => repairSearch B U) = some Ss ∧
        (∀ U ∈ W', ∀ v ∈ U, ∃ T ∈ Ss.flatten, v ∈ T) ∧
        (∀ T ∈ Ss.flatten, Module.finrank F₂ T = k ∧ Nondegenerate B T) ∧
        Ss.flatten.length ≤ (W'.map (fun U => repairCost (Module.finrank F₂ (radical B U)))).sum := by
  intro W'
  induction W' with
  | nil => intro _; exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons U rest ih =>
    intro hW
    obtain ⟨Ss, hm, h1, h2, h3⟩ := ih (fun V hV => hW V (List.mem_cons_of_mem _ hV))
    have hU : Module.finrank F₂ U = k := hW U List.mem_cons_self
    obtain ⟨-, ⟨S0, ⟨hc0, hn0⟩, hl0, hs0⟩, -, -⟩ := radical_repair B hB U (hU ▸ hk)
    refine ⟨S0 :: Ss, ?_, ?_, ?_, ?_⟩
    · simp [List.mapM_cons, hs0, hm]
    · intro V hV v hv
      rcases List.mem_cons.mp hV with rfl | hV
      · obtain ⟨T, hT, hvT⟩ := hc0 v hv
        exact ⟨T, by simp [List.flatten_cons, hT], hvT⟩
      · obtain ⟨T, hT, hvT⟩ := h1 V hV v hv
        exact ⟨T, by simp only [List.flatten_cons]; exact List.mem_append_right _ hT, hvT⟩
    · intro T hT
      rw [List.flatten_cons] at hT
      rcases List.mem_append.mp hT with hT | hT
      · obtain ⟨a, b⟩ := hn0 T hT
        exact ⟨a.trans hU, b⟩
      · exact h2 T hT
    · simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
      omega
lemma nc_output {N : ℕ} (B : Form N) (hB : IsSymplectic B) (k : ℕ) (hk : Even k)
    (W : List (Submodule F₂ (Binary N))) (hWc : IsKCover k W)
    (hWl : W.length ≤ 2 * 2 ^ (N - k)) (g : Coordinates N) (hg : coordinateCheck B W g) :
    ∃ S, repairedOutput B W g = some S ∧ IsGoodCover B k S ∧ S.length ≤ 6 * 2 ^ (N - k) := by
  obtain ⟨hWcov, hWk⟩ := hWc
  obtain ⟨Ss, hm, h1, h2, h3⟩ := nc_mapM B hB k hk (W.map fun U => U.map g.toLinearMap)
    (by
      intro V hV
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hV
      rw [LinearEquiv.finrank_map_eq]; exact hWk U hU)
  refine ⟨Ss.flatten, ?_, ⟨⟨?_, fun T hT => (h2 T hT).1⟩, fun T hT => (h2 T hT).2⟩, ?_⟩
  · unfold repairedOutput
    rw [List.mapM_map] at hm
    rw [show (W.mapM fun U => repairSearch B (U.map g.toLinearMap)) = some Ss from hm]
    rfl
  · intro v _
    obtain ⟨U, hU, hvU⟩ := hWcov (g.symm v) Submodule.mem_top
    exact h1 (U.map g.toLinearMap) (List.mem_map.mpr ⟨U, hU, rfl⟩) v ⟨g.symm v, hvU, by simp⟩
  · have : (List.map (fun U => repairCost (Module.finrank F₂ (radical B U)))
        (W.map fun U => U.map g.toLinearMap)).sum = totalRepairCost B W g := by
      unfold totalRepairCost; rw [List.map_map]; rfl
    rw [this] at h3
    have hg' : totalRepairCost B W g ≤ 3 * W.length := hg
    omega
lemma nc_tail {N : ℕ} (B : Form N) (hB : IsSymplectic B) (k : ℕ) (hk : Even k)
    (hk2 : 2 ≤ k) (hkN : k ≤ N) (W : List (Submodule F₂ (Binary N)))
    (hW : ∀ U ∈ W, Module.finrank F₂ U = k) (j : ℕ) :
    0 ≤ trialTail B W j ∧ trialTail B W j ≤ (7 / 9 : ℝ) ^ j := by
  set R := Finset.univ.filter fun g : Coordinates N => ¬ coordinateCheck B W g with hRdef
  have hR := nc_rejected B hB k hk hk2 hkN W hW
  have hGpos : (0 : ℝ) < Fintype.card (Coordinates N) := by
    have : 0 < Fintype.card (Coordinates N) :=
      Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl _ _⟩
    exact_mod_cast this
  have hset : ((Finset.univ : Finset (Fin j → Coordinates N)).filter
      (fun gs => ∀ i, ¬ coordinateCheck B W (gs i))) = Fintype.piFinset (fun _ => R) := by
    ext gs; simp [Fintype.mem_piFinset, R]
  have heq : trialTail B W j = ((R.card : ℝ) / Fintype.card (Coordinates N)) ^ j := by
    simp only [trialTail]
    rw [hset, Fintype.card_piFinset, Fintype.card_fun, div_pow]
    simp
  rw [heq]
  have h0 : 0 ≤ (R.card : ℝ) / Fintype.card (Coordinates N) := by positivity
  refine ⟨pow_nonneg h0 j, pow_le_pow_left₀ h0 ?_ j⟩
  rw [div_le_iff₀ hGpos]; exact hR
end CliffordCert.Optimal
open CliffordCert.Optimal
theorem solution {N : ℕ} (B : Form N) (hB : IsSymplectic B)
    (k : ℕ) (hk : Even k) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    (∃ S : List (Submodule F₂ (Binary N)),
      IsGoodCover B k S ∧ S.length ≤ 6 * 2^(N-k)) ∧
    (∀ W : List (Submodule F₂ (Binary N)), IsKCover k W →
      W.length ≤ 2 * 2^(N-k) →
      (∃ g S, deterministicCoordinate B W = some g ∧ coordinateCheck B W g ∧
        repairedOutput B W g = some S ∧ IsGoodCover B k S ∧
        S.length ≤ 6*2^(N-k)) ∧
      (∀ g, coordinateCheck B W g → ∃ S,
        repairedOutput B W g = some S ∧ IsGoodCover B k S ∧
        S.length ≤ 6*2^(N-k)) ∧
      (∀ trials g, firstAccepted B W trials = some g → coordinateCheck B W g) ∧
      (∀ (gs : ℕ → Coordinates N) (j : ℕ),
        (j : ℕ∞) < stoppingTrial B W gs ↔ ∀ i < j, ¬ coordinateCheck B W (gs i)) ∧
      (∀ gs : ℕ → Coordinates N, (∃ j, coordinateCheck B W (gs j)) →
        ∃ S, stoppedOutput B W gs = some S ∧ IsGoodCover B k S ∧
          S.length ≤ 6*2^(N-k)) ∧
      (∀ j : ℕ, trialTail B W j ≤ (7/9 : ℝ)^j) ∧
      Filter.Tendsto (trialTail B W) Filter.atTop (nhds 0) ∧
      expectedTrials B W ≤ ENNReal.ofReal (9/2)) := by
  classical
  refine ⟨UB.good_cover_exists B hB k hk hk2 hkN, ?_⟩
  intro W hWc hWl
  have hWk := hWc.2
  have hacc : ∃ g, coordinateCheck B W g := by
    by_contra hne
    simp only [not_exists] at hne
    have hR := nc_rejected B hB k hk hk2 hkN W hWk
    have hGpos : (0 : ℝ) < Fintype.card (Coordinates N) := by
      have : 0 < Fintype.card (Coordinates N) :=
        Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl _ _⟩
      exact_mod_cast this
    have : (Finset.univ.filter fun g : Coordinates N => ¬ coordinateCheck B W g) = Finset.univ := by
      apply Finset.filter_true_of_mem; intro g _; exact hne g
    rw [this, Finset.card_univ] at hR
    linarith
  obtain ⟨g0, hg0⟩ := hacc
  refine ⟨?_, fun g hg => nc_output B hB k hk W hWc hWl g hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hd : deterministicCoordinate B W with
    | none =>
      exfalso
      unfold deterministicCoordinate at hd
      rw [List.find?_eq_none] at hd
      have := hd g0 (Finset.mem_toList.mpr (Finset.mem_univ _))
      simp only [decide_eq_true_eq] at this
      exact this hg0
    | some g =>
      have hg : coordinateCheck B W g := by
        unfold deterministicCoordinate at hd
        have := List.find?_some hd
        simpa using this
      obtain ⟨S, h1, h2, h3⟩ := nc_output B hB k hk W hWc hWl g hg
      exact ⟨g, S, rfl, hg, h1, h2, h3⟩
  · intro trials g h
    unfold firstAccepted at h
    have := List.find?_some h
    simpa using this
  · intro gs j
    unfold stoppingTrial
    split_ifs with h
    · rw [Nat.cast_lt, Nat.lt_succ_iff, Nat.le_find_iff]
    · simp only [not_exists] at h
      exact ⟨fun _ i _ => h i, fun _ => ENat.coe_lt_top j⟩
  · intro gs hex
    unfold stoppedOutput
    rw [dif_pos hex]
    exact nc_output B hB k hk W hWc hWl _ (Nat.find_spec hex)
  · intro j; exact (nc_tail B hB k hk hk2 hkN W hWk j).2
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 7/9) (by norm_num))
    · intro j; exact (nc_tail B hB k hk hk2 hkN W hWk j).1
    · intro j; exact (nc_tail B hB k hk hk2 hkN W hWk j).2
  · unfold expectedTrials
    calc ∑' j : ℕ, ENNReal.ofReal (trialTail B W j)
        ≤ ∑' j : ℕ, (ENNReal.ofReal (7 / 9)) ^ j := by
          apply ENNReal.tsum_le_tsum
          intro j
          rw [← ENNReal.ofReal_pow (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (nc_tail B hB k hk hk2 hkN W hWk j).2
      _ = (1 - ENNReal.ofReal (7 / 9))⁻¹ := ENNReal.tsum_geometric _
      _ = ENNReal.ofReal (9 / 2) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
            ← ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
