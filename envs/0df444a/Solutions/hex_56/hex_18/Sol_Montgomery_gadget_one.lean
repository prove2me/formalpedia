-- Prove2me | solution 1 for Montgomery.gadget_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:43:12.368277+00:00
-- url     : https://prove2.me/submissions/419025e6-2460-429b-b256-6e8e7833b288

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Theorems.hex_05.hex_5b.Thm_Montgomery_ind_pos
public import Theorems.hex_8e.hex_b9.Thm_Montgomery_ind_neg
public import Theorems.hex_5c.hex_45.Thm_Montgomery_ind_nonneg
public import Theorems.hex_43.hex_67.Thm_Montgomery_ind_and
public import Theorems.hex_c8.hex_83.Thm_Montgomery_abs_ind_sub_ind_le
public import Theorems.hex_b5.hex_d6.Thm_Montgomery_ind_mem_insert
public import Theorems.hex_6e.hex_0e.Thm_Montgomery_load_single_of_mem
public import Theorems.hex_4d.hex_f1.Thm_Montgomery_total_single_of_mem
public import Theorems.hex_3c.hex_1b.Thm_Montgomery_single_apply_eq_ind
public import Theorems.hex_f9.hex_8b.Thm_Montgomery_sum_ind_eq_le_one
public import Theorems.hex_94.hex_55.Thm_Montgomery_abs_avg_le
public import Theorems.hex_4e.hex_11.Thm_Montgomery_inv_card_le
public import Theorems.hex_14.hex_12.Thm_Montgomery_Dense_pos
public import Theorems.hex_46.hex_66.Thm_Montgomery_card_cl_meet_le
public import Theorems.hex_60.hex_25.Thm_Montgomery_card_sdiff_nbrIn_le
public import Theorems.hex_be.hex_a8.Thm_Montgomery_cl_univ
public import Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique
public import Theorems.hex_cf.hex_79.Thm_Montgomery_k_le_mul_k_erase
public import Theorems.hex_4d.hex_61.Thm_Montgomery_k_pos
public import Theorems.hex_f8.hex_ad.Thm_Montgomery_load_smul
public import Theorems.hex_d5.hex_01.Thm_Montgomery_load_sub
public import Theorems.hex_4b.hex_32.Thm_Montgomery_load_sum
public import Theorems.hex_49.hex_69.Thm_Montgomery_mem_cl_iff
public import Theorems.hex_be.hex_fe.Thm_Montgomery_mem_nbrIn_iff
public import Theorems.hex_b0.hex_94.Thm_Montgomery_total_smul
public import Theorems.hex_99.hex_bb.Thm_Montgomery_total_sub
public import Theorems.hex_62.hex_fa.Thm_Montgomery_total_sum


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
set_option maxHeartbeats 1000000
namespace Montgomery
theorem _root_.solution {n : ℕ} (hD : Dense G part n (1 / (8 * (r : ℝ) ^ 2))) (hr : 3 ≤ r)
    (hn : 8 * r ^ 2 ≤ n) {j : Fin r} {v v' : V} (hv : part v = j) (hv' : part v' = j)
    (hne : v ≠ v') (u : Fin r → V)
    (hu : ∀ i, i ≠ j → part (u i) = i ∧ G.Adj v (u i) ∧ G.Adj v' (u i)) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      (∀ p q, p ≠ q → load r G ψ p q = target₁ ((univ.erase j).image u) v v' p q) ∧
      ∀ K ∈ G.cliqueFinset r,
        |ψ K| ≤ if #(K ∩ (univ.erase j).image u) = 1 ∧ #(K ∩ {v, v'}) = 1 then
            (2 : ℝ) * n ^ 2 / k G part univ
          else if #(K ∩ (univ.erase j).image u) = 0 ∧ #(K ∩ {v, v'}) = 1 then
            2 * r * n / k G part univ
          else 0 := by
  have hG := hD.partite
  have hn0 : 0 < n := hD.pos v
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hnR : 8 * (r : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  set δ : ℝ := 1 / (8 * (r : ℝ) ^ 2) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδr : δ * r = 1 / (8 * r) := by
    rw [hδ]
    field_simp
  have hδr' : δ * r ≤ 1 / 2 := by
    rw [hδr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hk : (0 : ℝ) < k G part univ := by exact_mod_cast k_pos hD hδr' hn0 univ
  -- notation
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), J = univ.erase j := ⟨_, rfl⟩
  have hmemJ : ∀ l, l ∈ J ↔ l ≠ j := by
    intro l
    simp [hJ]
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = (univ.erase j).image u := ⟨_, rfl⟩
  rw [← hJ] at hU
  rw [← hJ, ← hU]
  have hcardJ : #J = r - 1 := by
    rw [hJ, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have hcardJR : (#J : ℝ) = r - 1 := by
    rw [hcardJ, Nat.cast_sub (by omega), Nat.cast_one]
  have hupart : ∀ l ∈ J, part (u l) = l := fun l hl => (hu l ((hmemJ l).1 hl)).1
  have huinj : ∀ l ∈ J, ∀ l' ∈ J, u l = u l' → l = l' := by
    intro l hl l' hl' h
    rw [← hupart l hl, ← hupart l' hl', h]
  have hmemU : ∀ z, z ∈ U ↔ ∃ l ∈ J, u l = z := by
    intro z
    rw [hU, mem_image]
  have hUpart : ∀ z ∈ U, part z ≠ j := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := (hmemU z).1 hz
    rw [hupart l hl]
    exact (hmemJ l).1 hl
  have hvU : v ∉ U := fun h => hUpart v h hv
  have hv'U : v' ∉ U := fun h => hUpart v' h hv'
  -- the family `ℋ`
  obtain ⟨ℋ, hℋ⟩ : ∃ ℋ : Finset (Finset V), ℋ = {A ∈ cl G part J | ∀ a ∈ A,
      G.Adj v a ∧ G.Adj v' a ∧ (∀ l, l ≠ j → l ≠ part a → G.Adj (u l) a) ∧ a ∉ U} :=
    ⟨_, rfl⟩
  have hmemℋ : ∀ A, A ∈ ℋ ↔ A ∈ cl G part J ∧ ∀ a ∈ A,
      G.Adj v a ∧ G.Adj v' a ∧ (∀ l, l ≠ j → l ≠ part a → G.Adj (u l) a) ∧ a ∉ U := by
    intro A
    rw [hℋ, mem_filter]
  have hAc : ∀ A ∈ ℋ, G.IsClique (A : Set V) ∧ A.image part = J :=
    fun A hA => (mem_cl_iff hG).1 ((hmemℋ A).1 hA).1
  have hApart : ∀ A ∈ ℋ, ∀ a ∈ A, part a ∈ J := by
    intro A hA a ha
    rw [← (hAc A hA).2]
    exact mem_image_of_mem part ha
  have hvA : ∀ A ∈ ℋ, v ∉ A := fun A hA h => (hmemJ _).1 (hApart A hA v h) hv
  have hv'A : ∀ A ∈ ℋ, v' ∉ A := fun A hA h => (hmemJ _).1 (hApart A hA v' h) hv'
  have hAU : ∀ A ∈ ℋ, ∀ a ∈ A, a ∉ U := fun A hA a ha => (((hmemℋ A).1 hA).2 a ha).2.2.2
  have hxne : ∀ x, (x = v ∨ x = v') → ∀ l ∈ J, x ≠ u l := by
    rintro x hx l hl rfl
    have := hupart l hl
    rcases hx with hx | hx
    · rw [hx, hv] at this
      exact (hmemJ l).1 hl this.symm
    · rw [hx, hv'] at this
      exact (hmemJ l).1 hl this.symm
  -- the cliques `A_l^x` and `A^x`
  let Al : Finset V → Fin r → V → Finset V := fun A l x =>
    insert x (insert (u l) (A.filter fun a => part a ≠ l))
  have hAlmem : ∀ A ∈ ℋ, ∀ l ∈ J, ∀ x, (x = v ∨ x = v') → Al A l x ∈ G.cliqueFinset r := by
    intro A hA l hl x hx
    have hA' := (hmemℋ A).1 hA
    have hxa : ∀ a ∈ A, G.Adj x a := fun a ha => by
      rcases hx with rfl | rfl
      exacts [(hA'.2 a ha).1, (hA'.2 a ha).2.1]
    have hxu : G.Adj x (u l) := by
      rcases hx with rfl | rfl
      exacts [(hu l ((hmemJ l).1 hl)).2.1, (hu l ((hmemJ l).1 hl)).2.2]
    have hpx : part x = j := by rcases hx with rfl | rfl <;> assumption
    rw [← cl_univ hG, mem_cl_iff hG]
    constructor
    · have c0 : G.IsClique ((A.filter fun a => part a ≠ l : Finset V) : Set V) :=
        SimpleGraph.IsClique.subset (coe_subset.2 (filter_subset _ _)) (hAc A hA).1
      have c1 : G.IsClique (insert (u l) ((A.filter fun a => part a ≠ l : Finset V) : Set V)) :=
        c0.insert fun b hb _ => by
          have hb' := mem_filter.1 hb
          exact (hA'.2 b hb'.1).2.2.1 l ((hmemJ l).1 hl) (Ne.symm hb'.2)
      have c2 : G.IsClique (insert x (insert (u l)
          ((A.filter fun a => part a ≠ l : Finset V) : Set V))) :=
        c1.insert fun b hb _ => by
          rcases hb with rfl | hb
          · exact hxu
          · exact hxa b (mem_filter.1 hb).1
      simp only [Al, coe_insert]
      exact c2
    · refine eq_univ_of_forall fun m => ?_
      simp only [Al, image_insert, mem_insert]
      by_cases h1 : m = j
      · exact Or.inl (h1.trans hpx.symm)
      by_cases h2 : m = l
      · exact Or.inr (Or.inl (h2.trans (hupart l hl).symm))
      right; right
      have : m ∈ A.image part := by rw [(hAc A hA).2]; exact (hmemJ m).2 h1
      obtain ⟨a, ha, rfl⟩ := mem_image.1 this
      exact mem_image_of_mem part (mem_filter.2 ⟨ha, h2⟩)
  have hAxmem : ∀ A ∈ ℋ, ∀ x, (x = v ∨ x = v') → insert x A ∈ G.cliqueFinset r := by
    intro A hA x hx
    have hA' := (hmemℋ A).1 hA
    have hpx : part x = j := by rcases hx with rfl | rfl <;> assumption
    rw [← cl_univ hG, mem_cl_iff hG]
    constructor
    · rw [coe_insert]
      refine (hAc A hA).1.insert fun b hb _ => ?_
      rcases hx with rfl | rfl
      exacts [(hA'.2 b hb).1, (hA'.2 b hb).2.1]
    · rw [image_insert, (hAc A hA).2, hpx, hJ, insert_erase (mem_univ j)]
  -- membership indicators
  have hindAl : ∀ A ∈ ℋ, ∀ l ∈ J, ∀ x, (x = v ∨ x = v') → ∀ p,
      ind (p ∈ Al A l x) = ind (p = x) + ind (p = u l) + ind (p ∈ A) -
        ind (p ∈ A ∧ part p = l) := by
    intro A hA l hl x hx p
    have hx1 : x ∉ insert (u l) (A.filter fun a => part a ≠ l) := by
      rw [mem_insert, mem_filter, not_or]
      refine ⟨hxne x hx l hl, fun h => ?_⟩
      rcases hx with rfl | rfl
      exacts [hvA A hA h.1, hv'A A hA h.1]
    have hx2 : u l ∉ A.filter fun a => part a ≠ l := fun h =>
      (mem_filter.1 h).2 (hupart l hl)
    simp only [Al]
    rw [ind_mem_insert hx1, ind_mem_insert hx2]
    have : ind (p ∈ A.filter fun a => part a ≠ l) = ind (p ∈ A) - ind (p ∈ A ∧ part p = l) := by
      by_cases h1 : p ∈ A <;> by_cases h2 : part p = l <;> simp [ind, h1, h2]
    rw [this]
    ring
  have hindAx : ∀ A ∈ ℋ, ∀ x, (x = v ∨ x = v') → ∀ p,
      ind (p ∈ insert x A) = ind (p = x) + ind (p ∈ A) := by
    intro A hA x hx p
    refine ind_mem_insert ?_ p
    rcases hx with rfl | rfl
    exacts [hvA A hA, hv'A A hA]
  have hsumα : ∀ A ∈ ℋ, ∀ p, ∑ l ∈ J, ind (p ∈ A ∧ part p = l) = ind (p ∈ A) := by
    intro A hA p
    simp_rw [ind_and]
    rw [← mul_sum]
    by_cases hp : p ∈ A
    · have : ∑ l ∈ J, ind (part p = l) = 1 := by
        unfold ind
        rw [sum_ite_eq, if_pos (hApart A hA p hp)]
      rw [this, mul_one]
    · rw [ind_neg hp, zero_mul]
  have hsumμ : ∀ p, ∑ l ∈ J, ind (p = u l) = ind (p ∈ U) := by
    intro p
    unfold ind
    rw [sum_boole]
    by_cases hp : p ∈ U
    · obtain ⟨l₀, hl₀, rfl⟩ := (hmemU p).1 hp
      have : ({l ∈ J | u l₀ = u l} : Finset (Fin r)) = {l₀} := by
        ext l
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hl, h⟩
          exact (huinj l₀ hl₀ l hl h).symm
        · rintro rfl
          exact ⟨hl₀, rfl⟩
      rw [this, card_singleton, if_pos hp]
      norm_num
    · have : ({l ∈ J | p = u l} : Finset (Fin r)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro l hl h
        exact hp ((hmemU p).2 ⟨l, hl, h.symm⟩)
      rw [this, card_empty, if_neg hp]
      norm_num
  -- the weighting
  let ψA : Finset V → Finset V → ℝ := fun A =>
    ∑ l ∈ J, (Pi.single (Al A l v) 1 - Pi.single (Al A l v') 1) -
      ((r : ℝ) - 2) • (Pi.single (insert v A) 1 - Pi.single (insert v' A) 1)
  have hload : ∀ A ∈ ℋ, ∀ p q, p ≠ q → load r G (ψA A) p q = target₁ U v v' p q := by
    intro A hA p q hpq
    simp only [ψA, load_sub, load_sum, load_smul]
    have hper : ∀ l ∈ J, load r G (Pi.single (Al A l v) 1) p q -
        load r G (Pi.single (Al A l v') 1) p q =
        (ind (p = v) * ind (q = v) - ind (p = v') * ind (q = v')) +
          (ind (p = u l) + ind (p ∈ A) - ind (p ∈ A ∧ part p = l)) *
            (ind (q = v) - ind (q = v')) +
          (ind (p = v) - ind (p = v')) *
            (ind (q = u l) + ind (q ∈ A) - ind (q ∈ A ∧ part q = l)) := by
      intro l hl
      rw [load_single_of_mem (hAlmem A hA l hl v (Or.inl rfl)),
        load_single_of_mem (hAlmem A hA l hl v' (Or.inr rfl)),
        hindAl A hA l hl v (Or.inl rfl) p, hindAl A hA l hl v (Or.inl rfl) q,
        hindAl A hA l hl v' (Or.inr rfl) p, hindAl A hA l hl v' (Or.inr rfl) q]
      ring
    rw [sum_congr rfl hper, sum_add_distrib, sum_add_distrib, sum_const, ← sum_mul, ← mul_sum,
      sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_const, sum_const,
      hsumμ p, hsumμ q, hsumα A hA p, hsumα A hA q, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      hcardJR, load_single_of_mem (hAxmem A hA v (Or.inl rfl)),
      load_single_of_mem (hAxmem A hA v' (Or.inr rfl)), hindAx A hA v (Or.inl rfl) p,
      hindAx A hA v (Or.inl rfl) q, hindAx A hA v' (Or.inr rfl) p,
      hindAx A hA v' (Or.inr rfl) q]
    have h0 : ind (p = v) * ind (q = v) = 0 := by
      by_cases h : p = v
      · rw [ind_neg (show ¬ q = v from fun h' => hpq (h.trans h'.symm)), mul_zero]
      · rw [ind_neg h, zero_mul]
    have h0' : ind (p = v') * ind (q = v') = 0 := by
      by_cases h : p = v'
      · rw [ind_neg (show ¬ q = v' from fun h' => hpq (h.trans h'.symm)), mul_zero]
      · rw [ind_neg h, zero_mul]
    unfold target₁
    linear_combination h0 - h0'
  have htotal : ∀ A ∈ ℋ, total r G (ψA A) = 0 := by
    intro A hA
    simp only [ψA, total_sub, total_sum, total_smul]
    rw [sum_eq_zero fun l hl => by
      rw [total_single_of_mem (hAlmem A hA l hl v (Or.inl rfl)),
        total_single_of_mem (hAlmem A hA l hl v' (Or.inr rfl)), sub_self],
      total_single_of_mem (hAxmem A hA v (Or.inl rfl)),
      total_single_of_mem (hAxmem A hA v' (Or.inr rfl))]
    ring
  -- the support of `ψ_A`
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V, Y = {v, v'} := ⟨_, rfl⟩
  rw [← hY]
  have hvY : v ∈ Y := by simp [hY]
  have hv'Y : v' ∈ Y := by simp [hY]
  have hAlK : ∀ A ∈ ℋ, ∀ l ∈ J, ∀ x, (x = v ∨ x = v') → ∀ K, K = Al A l x →
      u l ∈ K ∧ #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1 ∧
        A ∈ (P part l).image fun a => insert a (K \ insert v (insert v' {u l})) := by
    intro A hA l hl x hx K hK
    subst hK
    have hxU : x ∉ U := by rcases hx with rfl | rfl; exacts [hvU, hv'U]
    have hulY : u l ∉ Y := by
      rw [hY, mem_insert, mem_singleton, not_or]
      exact ⟨(hxne v (Or.inl rfl) l hl).symm, (hxne v' (Or.inr rfl) l hl).symm⟩
    refine ⟨by simp [Al], ?_, ?_, ?_⟩
    · have : Al A l x ∩ U = {u l} := by
        ext z
        simp only [Al, mem_inter, mem_insert, mem_filter, mem_singleton]
        constructor
        · rintro ⟨h1 | h1 | ⟨h1, _⟩, h2⟩
          · exact absurd (h1 ▸ h2) hxU
          · exact h1
          · exact absurd h2 (hAU A hA z h1)
        · rintro rfl
          exact ⟨Or.inr (Or.inl rfl), (hmemU _).2 ⟨l, hl, rfl⟩⟩
      rw [this, card_singleton]
    · have : Al A l x ∩ Y = {x} := by
        ext z
        simp only [Al, mem_inter, mem_insert, mem_filter, mem_singleton]
        constructor
        · rintro ⟨h1 | h1 | ⟨h1, _⟩, h2⟩
          · exact h1
          · exact absurd (h1 ▸ h2) hulY
          · rw [hY, mem_insert, mem_singleton] at h2
            rcases h2 with rfl | rfl
            exacts [absurd h1 (hvA A hA), absurd h1 (hv'A A hA)]
        · rintro rfl
          exact ⟨Or.inl rfl, by rcases hx with rfl | rfl; exacts [hvY, hv'Y]⟩
      rw [this, card_singleton]
    · have hlA : l ∈ A.image part := by rw [(hAc A hA).2]; exact hl
      obtain ⟨a, ha, hal⟩ := mem_image.1 hlA
      refine mem_image.2 ⟨a, by simp [P, hal], ?_⟩
      ext z
      simp only [Al, mem_insert, mem_sdiff, mem_filter, mem_singleton, not_or]
      constructor
      · rintro (rfl | ⟨h1 | h1 | ⟨h1, h1'⟩, h2, h3, h4⟩)
        · exact ha
        · exact absurd h1 (by rcases hx with rfl | rfl; exacts [h2, h3])
        · exact absurd h1 h4
        · exact h1
      · intro hz
        by_cases hza : z = a
        · exact Or.inl hza
        · right
          have hzl : part z ≠ l := fun h => hza (injOn_part_of_isClique hG (hAc A hA).1 hz ha
            (h.trans hal.symm))
          refine ⟨Or.inr (Or.inr ⟨hz, hzl⟩), fun h => hvA A hA (h ▸ hz),
            fun h => hv'A A hA (h ▸ hz), fun h => hzl (h ▸ hupart l hl)⟩
  have hAxK : ∀ A ∈ ℋ, ∀ x, (x = v ∨ x = v') → ∀ K, K = insert x A →
      #(K ∩ U) = 0 ∧ #(K ∩ Y) = 1 ∧ A = K \ Y := by
    intro A hA x hx K hK
    subst hK
    have hxU : x ∉ U := by rcases hx with rfl | rfl; exacts [hvU, hv'U]
    have hxY : x ∈ Y := by rcases hx with rfl | rfl; exacts [hvY, hv'Y]
    have hdisjY : Disjoint A Y := by
      rw [disjoint_left]
      intro a ha haY
      rw [hY, mem_insert, mem_singleton] at haY
      rcases haY with rfl | rfl
      exacts [hvA A hA ha, hv'A A hA ha]
    refine ⟨?_, ?_, ?_⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_inter, mem_insert] at hz
      rcases hz with ⟨rfl | hz, hzU⟩
      exacts [hxU hzU, hAU A hA z hz hzU]
    · rw [insert_inter_of_mem hxY, disjoint_iff_inter_eq_empty.1 hdisjY, insert_empty,
        card_singleton]
    · rw [insert_sdiff_of_mem _ hxY, sdiff_eq_self_of_disjoint hdisjY]
  -- bounds on `|ψ_A K|`
  have hbound : ∀ A ∈ ℋ, ∀ K : Finset V, |ψA A K| ≤
      ∑ l ∈ J, ind (K = Al A l v ∨ K = Al A l v') +
        ((r : ℝ) - 2) * ind (K = insert v A ∨ K = insert v' A) := by
    intro A hA K
    simp only [ψA, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      single_apply_eq_ind]
    have hr2 : (0 : ℝ) ≤ r - 2 := by linarith
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => abs_ind_sub_ind_le _ _)
    · rw [abs_mul, abs_of_nonneg hr2]
      exact mul_le_mul_of_nonneg_left (abs_ind_sub_ind_le _ _) hr2
  -- `ℋ` is large
  have hcard : (k G part univ : ℝ) / (2 * n) ≤ #ℋ := by
    obtain ⟨B, hB⟩ : ∃ B : Finset V, B = (univ.filter fun z => ¬ (G.Adj v z ∧ G.Adj v' z ∧
        (∀ l, l ≠ j → l ≠ part z → G.Adj (u l) z) ∧ z ∉ U)) := ⟨_, rfl⟩
    have hBl : ∀ m ∈ J, (#{z ∈ B | part z = m} : ℝ) ≤ 1 / (4 * r) * n := by
      intro m hm
      have hmj := (hmemJ m).1 hm
      have hsub : {z ∈ B | part z = m} ⊆ (P part m \ nbrIn G part v m) ∪
          (P part m \ nbrIn G part v' m) ∪
          ((J.erase m).biUnion fun l => P part m \ nbrIn G part (u l) m) ∪ {u m} := by
        intro z hz
        rw [hB] at hz
        simp only [mem_filter, mem_univ, true_and] at hz
        obtain ⟨hbad, hzm⟩ := hz
        have hzP : z ∈ P part m := by simp [P, hzm]
        by_cases a1 : G.Adj v z
        · by_cases a2 : G.Adj v' z
          · by_cases a3 : ∀ l, l ≠ j → l ≠ part z → G.Adj (u l) z
            · have a4 : z ∈ U := by
                by_contra h
                exact hbad ⟨a1, a2, a3, h⟩
              obtain ⟨l, hl, rfl⟩ := (hmemU _).1 a4
              have : l = m := (hupart l hl).symm.trans hzm
              subst this
              exact mem_union_right _ (mem_singleton_self _)
            · push Not at a3
              obtain ⟨l, hlj, hlz, hadj⟩ := a3
              refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨l,
                mem_erase.2 ⟨by rw [← hzm]; exact hlz, (hmemJ l).2 hlj⟩,
                mem_sdiff.2 ⟨hzP, fun h => hadj (mem_nbrIn_iff.1 h).1⟩⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_sdiff.2 ⟨hzP, fun h => a2 (mem_nbrIn_iff.1 h).1⟩)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_sdiff.2 ⟨hzP, fun h => a1 (mem_nbrIn_iff.1 h).1⟩)))
      have e1 : (#{z ∈ B | part z = m} : ℝ) ≤ #(P part m \ nbrIn G part v m) +
          #(P part m \ nbrIn G part v' m) +
          ∑ l ∈ J.erase m, (#(P part m \ nbrIn G part (u l) m) : ℝ) + 1 := by
        have := (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add
          ((card_union_le _ _).trans (add_le_add (card_union_le _ _) card_biUnion_le))
          (card_singleton _).le))
        exact_mod_cast this
      have b1 := card_sdiff_nbrIn_le hD v m (by rw [hv]; exact hmj)
      have b2 := card_sdiff_nbrIn_le hD v' m (by rw [hv']; exact hmj)
      have b3 : ∑ l ∈ J.erase m, (#(P part m \ nbrIn G part (u l) m) : ℝ) ≤
          (r - 2) * (δ * n) := by
        calc ∑ l ∈ J.erase m, (#(P part m \ nbrIn G part (u l) m) : ℝ)
            ≤ ∑ _l ∈ J.erase m, δ * n := sum_le_sum fun l hl => by
              have hl' := mem_erase.1 hl
              exact card_sdiff_nbrIn_le hD (u l) m (by rw [hupart l hl'.2]; exact hl'.1.symm)
          _ = (r - 2) * (δ * n) := by
              rw [sum_const, nsmul_eq_mul, card_erase_of_mem hm, hcardJ,
                Nat.cast_sub (by omega : 1 ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]
              ring
      have hδn : δ * n * r = n / (8 * r) := by
        rw [mul_right_comm, hδr]
        ring
      have h1 : (1 : ℝ) ≤ n / (8 * r) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h2 : 1 / (4 * (r : ℝ)) * n = n / (8 * r) + n / (8 * r) := by
        field_simp
        ring
      nlinarith
    have hbad := card_cl_meet_le hD hδr' J B (by positivity) hBl
    have hsplit := card_filter_add_card_filter_not (s := cl G part J)
      (fun A => ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ (∀ l, l ≠ j → l ≠ part a → G.Adj (u l) a) ∧
        a ∉ U)
    have heq : ({A ∈ cl G part J | ¬ ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧
        (∀ l, l ≠ j → l ≠ part a → G.Adj (u l) a) ∧ a ∉ U} : Finset (Finset V)) =
        {T ∈ cl G part J | ∃ z ∈ T, z ∈ B} := by
      ext T
      simp only [mem_filter, hB, mem_univ, true_and]
      push Not
      rfl
    rw [heq, ← hℋ] at hsplit
    have hkJ0 : (0 : ℝ) ≤ k G part J := Nat.cast_nonneg _
    have hbad' : (#{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} : ℝ) ≤ 1 / 2 * k G part J := by
      refine hbad.trans ?_
      have : (#J : ℝ) * (1 / (4 * r) * (1 + 2 * δ * r)) ≤ 1 / 2 := by
        rw [hcardJR, mul_assoc 2 δ, hδr]
        rw [show ((r : ℝ) - 1) * (1 / (4 * r) * (1 + 2 * (1 / (8 * r)))) =
          (r - 1) * (4 * r + 1) / (16 * r ^ 2) by field_simp; ring]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have hkJ : (k G part univ : ℝ) ≤ n * k G part J := by
      have := k_le_mul_k_erase hD univ (mem_univ j)
      rwa [← hJ] at this
    have hsplitR : (k G part J : ℝ) = #ℋ + #{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} := by
      unfold k
      exact_mod_cast hsplit.symm
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hinv : (#ℋ : ℝ)⁻¹ ≤ 2 * n / k G part univ := by
    refine (inv_card_le (by positivity) hcard).trans (le_of_eq ?_)
    rw [one_div_div]
  -- the gadget
  refine ⟨(#ℋ : ℝ)⁻¹ • ∑ A ∈ ℋ, ψA A, ?_, fun p q hpq => ?_, fun K _ => ?_⟩
  · rw [total_smul, total_sum, sum_eq_zero htotal, mul_zero]
  · have hℋpos : (0 : ℝ) < #ℋ := lt_of_lt_of_le (by positivity) hcard
    rw [load_smul, load_sum, sum_congr rfl fun A hA => hload A hA p q hpq, sum_const,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hℋpos.ne', one_mul]
  · refine (abs_avg_le ψA K _ fun A hA => hbound A hA K).trans ?_
    rw [sum_add_distrib, sum_comm, ← mul_sum]
    -- the transversal cliques
    have hT1 : ∀ l ∈ J, ∑ A ∈ ℋ, ind (K = Al A l v ∨ K = Al A l v') ≤
        n * ind (u l ∈ K ∧ #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1) := by
      intro l hl
      by_cases hc : u l ∈ K ∧ #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1
      · rw [ind_pos hc, mul_one]
        unfold ind
        rw [sum_boole]
        have hsub : ({A ∈ ℋ | K = Al A l v ∨ K = Al A l v'} : Finset (Finset V)) ⊆
            (P part l).image fun a => insert a (K \ insert v (insert v' {u l})) := by
          intro A hA
          obtain ⟨hA, hK⟩ := mem_filter.1 hA
          rcases hK with hK | hK
          · exact (hAlK A hA l hl v (Or.inl rfl) K hK).2.2.2
          · exact (hAlK A hA l hl v' (Or.inr rfl) K hK).2.2.2
        have := (card_le_card hsub).trans card_image_le
        rw [hD.card_part l] at this
        exact_mod_cast this
      · rw [ind_neg hc, mul_zero]
        refine sum_nonpos fun A hA => ?_
        rw [ind_neg]
        rintro (hK | hK)
        · obtain ⟨a1, a2, a3, _⟩ := hAlK A hA l hl v (Or.inl rfl) K hK
          exact hc ⟨a1, a2, a3⟩
        · obtain ⟨a1, a2, a3, _⟩ := hAlK A hA l hl v' (Or.inr rfl) K hK
          exact hc ⟨a1, a2, a3⟩
    have hT1sum : ∑ l ∈ J, ∑ A ∈ ℋ, ind (K = Al A l v ∨ K = Al A l v') ≤
        n * ind (#(K ∩ U) = 1 ∧ #(K ∩ Y) = 1) := by
      refine (sum_le_sum hT1).trans ?_
      simp_rw [ind_and]
      by_cases hc : #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1
      · rw [ind_pos hc.1, ind_pos hc.2]
        simp only [mul_one]
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left ?_ hn'.le).trans (le_of_eq (mul_one _))
        unfold ind
        rw [sum_boole]
        have : #{l ∈ J | u l ∈ K} ≤ 1 := by
          rw [← hc.1]
          rw [← card_image_of_injOn (s := {l ∈ J | u l ∈ K}) (f := u) fun l hl l' hl' h =>
            huinj l (mem_filter.1 hl).1 l' (mem_filter.1 hl').1 h]
          refine card_le_card fun z hz => ?_
          obtain ⟨l, hl, rfl⟩ := mem_image.1 hz
          exact mem_inter.2 ⟨(mem_filter.1 hl).2, (hmemU _).2 ⟨l, (mem_filter.1 hl).1, rfl⟩⟩
        exact_mod_cast this
      · rw [not_and_or] at hc
        rcases hc with hc | hc
        · rw [ind_neg hc]
          simp
        · rw [ind_neg hc]
          simp
    -- the cliques `A^x`
    have hT2 : ∑ A ∈ ℋ, ind (K = insert v A ∨ K = insert v' A) ≤
        ind (#(K ∩ U) = 0 ∧ #(K ∩ Y) = 1) := by
      by_cases hc : #(K ∩ U) = 0 ∧ #(K ∩ Y) = 1
      · rw [ind_pos hc]
        refine le_trans ?_ (sum_ind_eq_le_one ℋ (K \ Y))
        refine sum_le_sum fun A hA => ?_
        by_cases h : K = insert v A ∨ K = insert v' A
        · rw [ind_pos h, ind_pos]
          rcases h with h | h
          exacts [(hAxK A hA v (Or.inl rfl) K h).2.2, (hAxK A hA v' (Or.inr rfl) K h).2.2]
        · rw [ind_neg h]
          exact ind_nonneg _
      · rw [ind_neg hc]
        refine sum_nonpos fun A hA => ?_
        rw [ind_neg]
        rintro (h | h)
        · exact hc ⟨(hAxK A hA v (Or.inl rfl) K h).1, (hAxK A hA v (Or.inl rfl) K h).2.1⟩
        · exact hc ⟨(hAxK A hA v' (Or.inr rfl) K h).1, (hAxK A hA v' (Or.inr rfl) K h).2.1⟩
    have hinv0 : (0 : ℝ) ≤ (#ℋ : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hr2 : (0 : ℝ) ≤ r - 2 := by linarith
    have hsum := add_le_add hT1sum (mul_le_mul_of_nonneg_left hT2 hr2)
    refine (mul_le_mul_of_nonneg_left hsum hinv0).trans ?_
    by_cases c1 : #(K ∩ U) = 1 ∧ #(K ∩ Y) = 1
    · have c0 : ¬ (#(K ∩ U) = 0 ∧ #(K ∩ Y) = 1) := fun h => by omega
      rw [ind_pos c1, ind_neg c0, if_pos c1, mul_zero, add_zero, mul_one]
      calc (#ℋ : ℝ)⁻¹ * n ≤ 2 * n / k G part univ * n := mul_le_mul_of_nonneg_right hinv hn'.le
        _ = 2 * n ^ 2 / k G part univ := by ring
    · rw [ind_neg c1, if_neg c1, mul_zero, zero_add]
      by_cases c0 : #(K ∩ U) = 0 ∧ #(K ∩ Y) = 1
      · rw [ind_pos c0, if_pos c0, mul_one]
        calc (#ℋ : ℝ)⁻¹ * (r - 2) ≤ 2 * n / k G part univ * (r - 2) :=
              mul_le_mul_of_nonneg_right hinv hr2
          _ ≤ 2 * r * n / k G part univ := by
              rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk]
              nlinarith
      · rw [ind_neg c0, if_neg c0, mul_zero, mul_zero]
end Montgomery
