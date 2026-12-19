-- Prove2me | solution 1 for DelegUnique.unique_ircp_iff_strict_fractional_gue
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:21:17.686571+00:00
-- url     : https://prove2.me/submissions/8e6ea045-0e14-4b30-aa9b-317a9ec14479

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_35.hex_bf.Def_DelegUnique_IsStrictFractionalGUE
namespace DelegUnique

/-- **Unique IRCP iff strict fractional GUE** (arXiv:2602.21470v1, Appendix D, p. 43). A finite game
has a unique IRCP if and only if it admits a strict fractional GUE. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    (∃ μ : (∀ i, A i) → ℝ, IRCP u = {μ}) ↔ ∃ aStar : ∀ i, A i, IsStrictFractionalGUE u aStar := by
  constructor
  · rintro ⟨μ, hμ⟩
    have hne_A : ∀ i, Nonempty (A i) := fun i =>
      Fintype.card_pos_iff.1 (by have := hA i; omega)
    have hne_prof : Nonempty (∀ i, A i) := ⟨fun i => Classical.arbitrary (A i)⟩
    -- For each player i, construct a maximin strategy ν i and its guaranteed level M i
    have hmaximin : ∀ i : ι, ∃ (νi : A i → ℝ) (Mi : ℝ),
        Guarantees u i νi Mi ∧ ∀ (ν' : A i → ℝ) (c : ℝ), Guarantees u i ν' c → c ≤ Mi := by
      intro i
      let Δi : Set (A i → ℝ) := {p | (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1}
      have hΔi_ne : Δi.Nonempty := by
        refine ⟨pureLottery (Classical.arbitrary (A i)),
          fun b => by simp only [pureLottery]; split_ifs <;> norm_num, by simp [pureLottery]⟩
      have hΔi_closed : IsClosed Δi := by
        have h1 : IsClosed {p : A i → ℝ | ∀ b, 0 ≤ p b} := by
          simpa [Set.setOf_forall] using isClosed_iInter fun b =>
            isClosed_le continuous_const (continuous_apply b)
        have h2 : IsClosed {p : A i → ℝ | ∑ b, p b = 1} :=
          isClosed_eq (continuous_finset_sum _ fun b _ => continuous_apply b) continuous_const
        exact h1.inter h2
      have hΔi_sub : Δi ⊆ Set.Icc (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
        rintro p ⟨hnn, hsum⟩
        refine ⟨hnn, fun b => ?_⟩
        have hle : p b ≤ ∑ x, p x := Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ b)
        linarith
      have hΔi_compact : IsCompact Δi := isCompact_Icc.of_isClosed_subset hΔi_closed hΔi_sub
      let f : (A i → ℝ) → ℝ := fun p =>
        Finset.univ.inf' Finset.univ_nonempty (fun a => mixedAgainst u i p a)
      have hf_cont : Continuous f := by
        have hgen : ∀ (s : Finset (∀ j, A j)) (hs : s.Nonempty),
            Continuous (fun p => s.inf' hs (fun a => mixedAgainst u i p a)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | insert a s ha ih =>
            intro _
            by_cases hs : s.Nonempty
            · have heq : (fun p => (insert a s).inf' (Finset.insert_nonempty a s) (fun x => mixedAgainst u i p x)) =
                  (fun p => min (mixedAgainst u i p a) (s.inf' hs (fun x => mixedAgainst u i p x))) := by
                funext p; exact Finset.inf'_insert hs _
              rw [heq]
              exact (continuous_finset_sum _ fun b _ => (continuous_apply b).mul continuous_const).min (ih hs)
            · rcases Finset.not_nonempty_iff_eq_empty.1 hs with rfl
              have heq : (fun p => (insert a (∅ : Finset (∀ j, A j))).inf' (Finset.insert_nonempty a ∅) (fun x => mixedAgainst u i p x)) = (fun p => mixedAgainst u i p a) := by funext p; exact Finset.inf'_singleton (f := fun x => mixedAgainst u i p x) (b := a)
              rw [heq]
              exact continuous_finset_sum _ fun b _ => (continuous_apply b).mul continuous_const
        exact hgen Finset.univ Finset.univ_nonempty
      rcases hΔi_compact.exists_isMaxOn hΔi_ne hf_cont.continuousOn with ⟨νi, hνi_mem, hνi_max⟩
      refine ⟨νi, f νi, ⟨hνi_mem, fun a => Finset.inf'_le _ (Finset.mem_univ a)⟩, ?_⟩
      intro ν' c ⟨hν', hmix⟩
      have hc_le : c ≤ f ν' := Finset.le_inf' _ _ fun a _ => hmix a
      exact hc_le.trans (hνi_max hν')
    choose ν M hM_guar hM_max using hmaximin
    have hIRCP_iff : ∀ ρ : (∀ i, A i) → ℝ, ρ ∈ IRCP u ↔ IsDist ρ ∧ ∀ i, M i ≤ expU u ρ i := by
      intro ρ
      simp only [IRCP, Set.mem_setOf_eq]
      refine and_congr_right fun _ => ⟨fun h i => h i (ν i) (M i) (hM_guar i),
        fun h i ν' c hc => (hM_max i ν' c hc).trans (h i)⟩
    -- Helper: product of distributions is a distribution
    have hprod_dist : ∀ p : ∀ i, A i → ℝ, IsMixedProfile p → IsDist (productDist p) := by
      intro p hp
      refine ⟨fun a => Finset.prod_nonneg fun i _ => (hp i).1 (a i), ?_⟩
      simp only [productDist]; rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => (hp i).2
    -- Helper: if p i guarantees c, then expU u (productDist p) i ≥ c
    have hprod_guar : ∀ (p : ∀ i, A i → ℝ), IsMixedProfile p → ∀ (i : ι) (c : ℝ),
        Guarantees u i (p i) c → c ≤ expU u (productDist p) i := by
      intro p hp i c ⟨_, hmix⟩
      have hrew : expU u (productDist p) i =
          ∑ a, (∏ j ∈ Finset.univ.erase i, p j (a j)) *
            (p i (a i) * u i (Function.update a i (a i))) := by
        simp only [expU, productDist, Function.update_eq_self]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring
      -- Better: sum over a_{-i} via fiberwise or directly using productDist
      -- Actually: expU u (productDist p) i = ∑ a, productDist p a * mixedAgainst u i (p i) a!
      have hexp_mix : expU u (productDist p) i = ∑ a, productDist p a * mixedAgainst u i (p i) a := by
        simp only [mixedAgainst, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hdev_eq : ∀ b : A i, ∑ a, productDist p a * (p i b * u i (Function.update a i b)) =
            p i b * ∑ a, productDist p a * u i (Function.update a i b) := by
          intro b; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hdev_eq]
        -- Each devU equals fiber sum over a i = b
        have hfib : ∀ b : A i, p i b * ∑ a, productDist p a * u i (Function.update a i b) =
            ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = b), productDist p a * u i a := by
          intro b
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j => a i)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          have hshift : ∀ s : A i,
              ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = s),
                productDist p a * u i (Function.update a i b) =
              p i s * ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = b),
                (∏ j ∈ Finset.univ.erase i, p j (a j)) * u i a := by
            intro s
            rw [Finset.mul_sum]
            refine Finset.sum_nbij (fun a => Function.update a i b) ?_ ?_ ?_ ?_
            · intro a _; simp [Finset.mem_filter]
            · intro a₁ ha₁ a₂ ha₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
              ext j
              by_cases hj : j = i
              · subst hj; rw [ha₁, ha₂]
              · have := congr_fun heq j; simpa [Function.update_of_ne hj] using this
            · intro a ha
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              refine ⟨Function.update a i s, by simp, ?_⟩
              ext j
              by_cases hj : j = i
              · subst hj; simp [ha]
              · simp [Function.update_of_ne hj]
            · intro a ha
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              simp only [productDist]
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ha]
              have hprod_eq : ∏ j ∈ Finset.univ.erase i, p j (Function.update a i b j) =
                  ∏ j ∈ Finset.univ.erase i, p j (a j) :=
                Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [hprod_eq]; ring
          simp_rw [hshift]
          rw [← Finset.sum_mul, (hp i).2, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [productDist]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ha]; ring
        simp_rw [hfib]
        rw [Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j => a i)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        rfl
      rw [hexp_mix]
      have hpd := hprod_dist p hp
      calc c = ∑ a, productDist p a * c := by rw [← Finset.sum_mul, hpd.2, one_mul]
        _ ≤ ∑ a, productDist p a * mixedAgainst u i (p i) a :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmix a) (hpd.1 a)
    have hν_mixed : IsMixedProfile ν := fun i => (hM_guar i).1
    have hν_IRCP : productDist ν ∈ IRCP u :=
      (hIRCP_iff _).2 ⟨hprod_dist ν hν_mixed, fun i => hprod_guar ν hν_mixed i (M i) (hM_guar i)⟩
    have hμ_eq : μ = productDist ν := by
      rw [hμ, Set.mem_singleton_iff] at hν_IRCP; exact hν_IRCP.symm
    -- Every player's maximin strategy ν i must be pure
    have hpure_i : ∀ i : ι, ∃ b : A i, ν i = pureLottery b := by
      intro i
      let ν' : A i → (∀ j, A j → ℝ) := fun b => Function.update ν i (pureLottery b)
      have hν'_mixed : ∀ b, IsMixedProfile (ν' b) := by
        intro b j
        by_cases hj : j = i
        · subst hj; simp only [ν', Function.update_self]
          exact ⟨fun x => by simp only [pureLottery]; split_ifs <;> norm_num, by simp [pureLottery]⟩
        · simp only [ν', Function.update_of_ne hj]; exact hν_mixed j
      have hsum_exp : ∑ b, ν i b * expU u (productDist (ν' b)) i = expU u (productDist ν) i := by
        simp only [expU, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hprod_b : ∀ b, productDist (ν' b) a =
            (if a i = b then 1 else 0) * ∏ j ∈ Finset.univ.erase i, ν j (a j) := by
          intro b
          simp only [productDist]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          congr 1
          · simp [ν', pureLottery]
          · exact Finset.prod_congr rfl fun j hj => by
              simp [ν', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp_rw [hprod_b]
        have : ∑ b : A i, ν i b * ((if a i = b then 1 else 0) * (∏ j ∈ Finset.univ.erase i, ν j (a j)) * u i a) =
            (ν i (a i) * ∏ j ∈ Finset.univ.erase i, ν j (a j)) * u i a := by
          rw [Finset.sum_eq_single (a i)]
          · simp [mul_assoc]
          · intro b _ hb; simp [hb.symm]
          · simp
        rw [this]
        simp only [productDist]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hex_b : ∃ b : A i, M i ≤ expU u (productDist (ν' b)) i := by
        by_contra hall
        push Not at hall
        have hlt_sum : ∑ b, ν i b * expU u (productDist (ν' b)) i < ∑ b, ν i b * M i := by
          have hpos_ex : ∃ b, 0 < ν i b := by
            by_contra h0; push Not at h0
            have : ∑ b, ν i b = 0 := Finset.sum_eq_zero fun b _ => le_antisymm (h0 b) ((hν_mixed i).1 b)
            linarith [(hν_mixed i).2]
          rcases hpos_ex with ⟨b₀, hb₀⟩
          exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hall b).le ((hν_mixed i).1 b))
            ⟨b₀, Finset.mem_univ b₀, mul_lt_mul_of_pos_left (hall b₀) hb₀⟩
        rw [← Finset.sum_mul, (hν_mixed i).2, one_mul, hsum_exp] at hlt_sum
        have hge := (hIRCP_iff _).1 hν_IRCP |>.2 i
        linarith
      rcases hex_b with ⟨b, hb⟩
      have hmem' : productDist (ν' b) ∈ IRCP u := by
        refine (hIRCP_iff _).2 ⟨hprod_dist _ (hν'_mixed b), fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; exact hb
        · refine hprod_guar (ν' b) (hν'_mixed b) j (M j) ?_
          simp only [ν', Function.update_of_ne hj]; exact hM_guar j
      rw [hμ, Set.mem_singleton_iff, hμ_eq] at hmem'
      -- Marginal on coordinate i gives ν i = pureLottery b
      refine ⟨b, ?_⟩
      funext x
      have hmarg : ∀ p : ∀ j, A j → ℝ, IsMixedProfile p →
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = x), productDist p a = p i x := by
        intro p hp
        have hsub : ∀ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = x),
            productDist p a = p i x * ∏ j ∈ Finset.univ.erase i, p j (a j) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [productDist]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ha]
        rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
        -- Sum of product over j ≠ i equals 1
        have h1 : ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = x),
            ∏ j ∈ Finset.univ.erase i, p j (a j) = 1 := by
          have htot : ∑ a : ∀ j, A j, productDist p a = 1 := (hprod_dist p hp).2
          have hfib2 : ∀ s : A i,
              ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = s),
                ∏ j ∈ Finset.univ.erase i, p j (a j) =
              ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = x),
                ∏ j ∈ Finset.univ.erase i, p j (a j) := by
            intro s
            refine Finset.sum_nbij (fun a => Function.update a i x) ?_ ?_ ?_ ?_
            · intro a _; simp [Finset.mem_filter]
            · intro a₁ ha₁ a₂ ha₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
              ext j
              by_cases hj : j = i
              · subst hj; rw [ha₁, ha₂]
              · have := congr_fun heq j; simpa [Function.update_of_ne hj] using this
            · intro a ha
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              refine ⟨Function.update a i s, by simp, ?_⟩
              ext j
              by_cases hj : j = i
              · subst hj; simp [ha]
              · simp [Function.update_of_ne hj]
            · intro a _
              exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j => a i)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)] at htot
          have htot2 : ∑ s : A i, p i s * ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = s),
              ∏ j ∈ Finset.univ.erase i, p j (a j) = 1 := by
            rw [← htot]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a ha => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            simp only [productDist]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ha]
          simp_rw [hfib2] at htot2
          rw [← Finset.sum_mul, (hp i).2, one_mul] at htot2
          exact htot2
        rw [h1, mul_one]
      have h1 := hmarg (ν' b) (hν'_mixed b)
      have h2 := hmarg ν hν_mixed
      rw [hmem'] at h1
      rw [← h2, h1]
      simp [ν']
    choose aStar haStar using hpure_i
    have hprod_pure : productDist ν = pureDist aStar := by
      funext a
      simp only [productDist, pureDist]
      by_cases ha : a = aStar
      · subst ha
        simp only [↓reduceIte]
        exact Finset.prod_eq_one fun i _ => by rw [haStar i]; simp [pureLottery]
      · simp only [ha, ↓reduceIte]
        have hex : ∃ i, a i ≠ aStar i := by
          by_contra hall; push Not at hall; exact ha (funext hall)
        rcases hex with ⟨i, hi⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [haStar i]; simp [pureLottery, hi]
    have hμ_pure : μ = pureDist aStar := hμ_eq.trans hprod_pure
    -- Show M i = u i aStar for every i
    have hM_eq : ∀ i, M i = u i aStar := by
      intro i
      have hge_M : M i ≤ u i aStar := by
        have hmem : pureDist aStar ∈ IRCP u := by rw [← hμ_pure, hμ]; exact Set.mem_singleton _
        have := ((hIRCP_iff _).1 hmem).2 i
        simpa [expU, pureDist] using this
      by_contra hne_M
      have hlt_M : M i < u i aStar := lt_of_le_of_ne hge_M hne_M
      -- Pick b ≠ aStar i using hA i : 2 ≤ card (A i)
      have hex_b : ∃ b : A i, b ≠ aStar i := by
        by_contra hall
        push Not at hall
        have hle1 : Fintype.card (A i) ≤ 1 := by
          have hsub : (Finset.univ : Finset (A i)) ⊆ {aStar i} := fun x _ => by simp [hall x]
          have := Finset.card_le_card hsub
          simpa using this
        have := hA i; omega
      rcases hex_b with ⟨b, hb⟩
      set a' := Function.update aStar i b
      have ha'_ne : a' ≠ aStar := by
        intro h; have := congr_fun h i; simp [a'] at this; exact hb this
      -- Take ε ∈ (0, 1) small enough that (1 - ε) * u i aStar + ε * u i a' ≥ M i
      set d := max 1 (u i aStar - u i a')
      have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set ε := min ((1 : ℝ) / 2) ((u i aStar - M i) / (2 * d))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
      have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
      let ρ : (∀ j, A j) → ℝ := fun a => (1 - ε) * pureDist aStar a + ε * pureDist a' a
      have hρ_dist : IsDist ρ := by
        refine ⟨fun a => ?_, ?_⟩
        · dsimp only [ρ]
          have h1 : 0 ≤ pureDist aStar a := by simp only [pureDist]; split_ifs <;> norm_num
          have h2 : 0 ≤ pureDist a' a := by simp only [pureDist]; split_ifs <;> norm_num
          exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg hε_pos.le h2)
        · simp only [ρ, Finset.sum_add_distrib, ← Finset.mul_sum, pureDist,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hρ_exp : ∀ j, expU u ρ j = (1 - ε) * u j aStar + ε * u j a' := by
        intro j
        simp only [expU, ρ, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [pureDist]
      have hρ_IRCP : ρ ∈ IRCP u := by
        refine (hIRCP_iff _).2 ⟨hρ_dist, fun j => ?_⟩
        rw [hρ_exp j]
        by_cases hj : j = i
        · subst hj
          have hε_le : ε ≤ (u j aStar - M j) / (2 * d) := min_le_right _ _
          have hεd : ε * d ≤ (u j aStar - M j) / 2 := by
            have := mul_le_mul_of_nonneg_right hε_le (show 0 ≤ 2 * d by linarith)
            rw [div_mul_cancel₀ _ (by linarith)] at this
            linarith
          have hdiff_le : u j aStar - u j a' ≤ d := le_max_right _ _
          have : ε * (u j aStar - u j a') ≤ ε * d := mul_le_mul_of_nonneg_left hdiff_le hε_pos.le
          linarith
        · have hgj_star : M j ≤ u j aStar := by
            have hmem : pureDist aStar ∈ IRCP u := by rw [← hμ_pure, hμ]; exact Set.mem_singleton _
            have := ((hIRCP_iff _).1 hmem).2 j
            simpa [expU, pureDist] using this
          have hgj_a' : M j ≤ u j a' := by
            have hgj := (hM_guar j).2 a'
            rw [haStar j] at hgj
            simp only [mixedAgainst, pureLottery, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hgj
            have hupd : Function.update a' j (aStar j) = a' := by
              ext k
              by_cases hk : k = j
              · subst hk; simp [a', Function.update_of_ne hj]
              · simp [Function.update_of_ne hk]
            rwa [hupd] at hgj
          have h1 : (1 - ε) * M j ≤ (1 - ε) * u j aStar := mul_le_mul_of_nonneg_left hgj_star (by linarith)
          have h2 : ε * M j ≤ ε * u j a' := mul_le_mul_of_nonneg_left hgj_a' hε_pos.le
          linarith
      rw [hμ, Set.mem_singleton_iff, hμ_pure] at hρ_IRCP
      have hval := congr_fun hρ_IRCP a'
      simp [ρ, pureDist, ha'_ne] at hval
      linarith
    refine ⟨aStar, ?_, ?_, ?_⟩
    · rintro ⟨ρ, hρ, hle, i₀, hlt⟩
      have hmem : ρ ∈ IRCP u := (hIRCP_iff ρ).2 ⟨hρ, fun i => by rw [hM_eq i]; exact hle i⟩
      rw [hμ, Set.mem_singleton_iff, hμ_pure] at hmem
      rw [hmem] at hlt
      simp [expU, pureDist] at hlt
    · intro ρ hρ heq
      have hmem : ρ ∈ IRCP u := (hIRCP_iff ρ).2 ⟨hρ, fun i => by rw [hM_eq i, heq i]⟩
      rw [hμ, Set.mem_singleton_iff, hμ_pure] at hmem
      exact hmem
    · intro i a
      rw [← hM_eq i]
      have hgi := (hM_guar i).2 a
      rw [haStar i] at hgi
      simpa [mixedAgainst, pureLottery] using hgi
  · rintro ⟨aStar, hpareto, huniq, hsec⟩
    refine ⟨pureDist aStar, ?_⟩
    ext μ
    simp only [IRCP, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hμ, hguar⟩
      have hle : ∀ i, u i aStar ≤ expU u μ i := by
        intro i
        refine hguar i (pureLottery (aStar i)) (u i aStar) ⟨?_, ?_⟩
        · exact ⟨fun x => by simp only [pureLottery]; split_ifs <;> norm_num, by simp [pureLottery]⟩
        · intro a; simpa [mixedAgainst, pureLottery] using hsec i a
      have heq : ∀ i, expU u μ i = u i aStar := by
        intro i
        by_contra hne
        have hlt : u i aStar < expU u μ i := lt_of_le_of_ne (hle i) (Ne.symm hne)
        exact hpareto ⟨μ, hμ, hle, i, hlt⟩
      exact huniq μ hμ heq
    · rintro rfl
      refine ⟨⟨fun a => by simp only [pureDist]; split_ifs <;> norm_num, by simp [pureDist]⟩, ?_⟩
      intro i ν c ⟨hν, hmix⟩
      have hexp : expU u (pureDist aStar) i = u i aStar := by simp [expU, pureDist]
      rw [hexp]
      have hdev_le : ∀ b : A i, u i (Function.update aStar i b) ≤ u i aStar := by
        intro b
        by_contra hgt
        push Not at hgt
        set a' := Function.update aStar i b
        refine hpareto ⟨pureDist a',
          ⟨fun a => by simp only [pureDist]; split_ifs <;> norm_num, by simp [pureDist]⟩, ?_, i, ?_⟩
        · intro j
          simp only [expU, pureDist, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          by_cases hj : j = i
          · subst hj; exact hgt.le
          · have hupd : Function.update a' j (aStar j) = a' := by
              ext k
              by_cases hk : k = j
              · subst hk; simp [a', Function.update_of_ne hj]
              · simp [Function.update_of_ne hk]
            simpa [hupd] using hsec j a'
        · simpa [expU, pureDist] using hgt
      have hmix_le : mixedAgainst u i ν aStar ≤ u i aStar := by
        calc mixedAgainst u i ν aStar
            = ∑ b, ν b * u i (Function.update aStar i b) := rfl
          _ ≤ ∑ b, ν b * u i aStar :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hdev_le b) (hν.1 b)
          _ = u i aStar := by rw [← Finset.sum_mul, hν.2, one_mul]
      linarith [hmix aStar]

end DelegUnique

