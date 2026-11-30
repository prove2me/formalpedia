-- Prove2me | solution 1 for Montgomery.move_to_clique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:22:59.46653+00:00
-- url     : https://prove2.me/submissions/43c3d377-fc12-4a27-816c-258832bd7842

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_ce.hex_88.Thm_Montgomery_mem_liftF
public import Theorems.hex_ce.hex_7b.Thm_Montgomery_mem_restrF
public import Theorems.hex_48.hex_4f.Thm_Montgomery_liftF_restrF
public import Theorems.hex_e6.hex_29.Thm_Montgomery_card_liftF
public import Theorems.hex_69.hex_ec.Thm_Montgomery_card_restrF
public import Theorems.hex_73.hex_41.Thm_Montgomery_mem_cliqueFinset_indG
public import Theorems.hex_b4.hex_35.Thm_Montgomery_load_extW
public import Theorems.hex_53.hex_5b.Thm_Montgomery_load_extW_of_not_mem
public import Theorems.hex_6e.hex_69.Thm_Montgomery_total_extW
public import Theorems.hex_ae.hex_9e.Thm_Montgomery_card_cliqueFinset_indG
public import Theorems.hex_92.hex_5a.Thm_Montgomery_sum_vload_part
public import Theorems.hex_33.hex_ba.Thm_Montgomery_zVert_le_of_dense
public import Theorems.hex_46.hex_f7.Thm_Montgomery_Dense_card_univ
public import Theorems.hex_1e.hex_a7.Thm_Montgomery_Dense_mono
public import Theorems.hex_14.hex_12.Thm_Montgomery_Dense_pos
public import Theorems.hex_08.hex_6f.Thm_Montgomery_SignOK_mono
public import Theorems.hex_c1.hex_d1.Thm_Montgomery_card_ext_ge
public import Theorems.hex_60.hex_25.Thm_Montgomery_card_sdiff_nbrIn_le
public import Theorems.hex_be.hex_a8.Thm_Montgomery_cl_univ
public import Theorems.hex_34.hex_53.Thm_Montgomery_image_part_eq_univ
public import Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique
public import Theorems.hex_4d.hex_61.Thm_Montgomery_k_pos
public import Theorems.hex_1b.hex_a6.Thm_Montgomery_load_add
public import Theorems.hex_fb.hex_f7.Thm_Montgomery_load_comm
public import Theorems.hex_f8.hex_ad.Thm_Montgomery_load_smul
public import Theorems.hex_be.hex_fe.Thm_Montgomery_mem_nbrIn_iff
public import Theorems.hex_52.hex_67.Thm_Montgomery_move_all
public import Theorems.hex_e3.hex_fd.Thm_Montgomery_sum_load_nbrIn
public import Theorems.hex_b0.hex_94.Thm_Montgomery_total_smul


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
set_option maxHeartbeats 4000000
namespace Montgomery
theorem _root_.solution {n : ℕ} (hD : Dense G part n (1 / (16 * (r : ℝ) ^ 2))) (hr : 3 ≤ r)
    (hn : 16 * r ^ 2 ≤ n) {zv : V → ℝ} {z : V → V → ℝ} (hz : Corrections G part zv z)
    (hzero : ∀ i, ∑ v ∈ P part i, zv v = 0) {K : Finset V} (hK : K ∈ G.cliqueFinset r) :
    ∃ φ : Finset V → ℝ,
      -- H1
      (∀ p q, G.Adj p q → load r G φ p q = z p q) ∧
      -- H2
      ∀ K' ∈ G.cliqueFinset r, |φ K'| ≤ cliqueBound G part n K K' := by
  classical
  have hG := hD.partite
  obtain ⟨hKc, hKr⟩ := SimpleGraph.mem_cliqueFinset_iff.1 hK
  have hrpos : 0 < r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (16 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  rw [← hδ] at hD
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδr : δ * r = 1 / (16 * r) := by
    rw [hδ]
    field_simp
  have hδr' : δ * r ≤ 1 / 2 := by
    rw [hδr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ8 : δ * (8 * r) ≤ 1 := by
    have : δ * (8 * r) = 8 * (δ * r) := by ring
    rw [this, hδr, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hδ9 : 9 * (δ * r) ≤ 1 := by
    rw [hδr, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hKne : K.Nonempty := card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hKne
  have hn0 : 0 < n := hD.pos x0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR : 16 * (r : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) < k G part univ := by exact_mod_cast k_pos hD hδr' hn0 univ
  have hδn : δ * n = n / (16 * r ^ 2) := by rw [hδ]; ring
  -- the vertices of `K`
  have himg := image_part_eq_univ hG hK
  have hKpart : ∀ i, ∃ x ∈ K, part x = i := fun i => by
    have : i ∈ K.image part := by rw [himg]; exact mem_univ i
    simpa using this
  choose vK hvK using hKpart
  have hKinj := injOn_part_of_isClique hG hKc
  have hKuniq : ∀ x ∈ K, x = vK (part x) := fun x hx =>
    hKinj hx (hvK (part x)).1 (hvK (part x)).2.symm
  -- common neighbourhoods of `K` in each part
  let A : Fin r → Finset V := fun i => ext G part (K.filter fun x => part x ≠ i) i
  have hA_card : ∀ i, (1 - r * δ) * n ≤ #(A i) := by
    intro i
    have h := card_ext_ge hD (K.filter fun x => part x ≠ i) i fun y hy => (mem_filter.1 hy).2
    have hc : (#(K.filter fun x => part x ≠ i) : ℝ) ≤ r := by
      exact_mod_cast (card_filter_le _ _).trans hKr.le
    have : (1 - r * δ) * n ≤ (1 - #(K.filter fun x => part x ≠ i) * δ) * n := by
      apply mul_le_mul_of_nonneg_right _ hn'.le
      nlinarith
    exact this.trans h
  have hA_sub : ∀ i, A i ⊆ P part i := fun i => filter_subset _ _
  have hA_adj : ∀ i, ∀ x ∈ A i, ∀ l, l ≠ i → G.Adj (vK l) x := by
    intro i x hx l hl
    exact (mem_filter.1 hx).2 (vK l) (mem_filter.2 ⟨(hvK l).1, by rw [(hvK l).2]; exact hl⟩)
  have hvA : ∀ i, vK i ∈ A i := by
    intro i
    refine mem_filter.2 ⟨by simp [P, (hvK i).2], fun y hy => ?_⟩
    obtain ⟨hyK, hyi⟩ := mem_filter.1 hy
    exact hKc hyK (hvK i).1 fun h => hyi (h ▸ (hvK i).2)
  -- the size of the traces of `U`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n - n / (8 * r) := ⟨_, rfl⟩
  have hdiv_le : ((n / (8 * r) : ℕ) : ℝ) ≤ n / (8 * r) := by
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := 8 * r)
    push_cast at this
    exact this
  have hdiv_ge : (n : ℝ) / (8 * r) - 1 ≤ ((n / (8 * r) : ℕ) : ℝ) := by
    have h1 := Nat.lt_div_mul_add (a := n) (b := 8 * r) (by positivity)
    have h2 : (n : ℝ) < (n / (8 * r) : ℕ) * (8 * r) + 8 * r := by exact_mod_cast h1
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith
  have hdiv_n : n / (8 * r) ≤ n := Nat.div_le_self _ _
  have hmR : (m : ℝ) = n - ((n / (8 * r) : ℕ) : ℝ) := by
    rw [hm, Nat.cast_sub hdiv_n]
  have hm_le : m ≤ n := by rw [hm]; exact Nat.sub_le _ _
  have hm_leR : (m : ℝ) ≤ n := by exact_mod_cast hm_le
  have hm_lo : (n : ℝ) - n / (8 * r) ≤ m := by rw [hmR]; linarith
  have hm_hi : (m : ℝ) ≤ n - n / (8 * r) + 1 := by rw [hmR]; linarith
  have hn_8r : (n : ℝ) / (8 * r) ≤ n / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hm_big : 23 / 24 * (n : ℝ) ≤ m := by linarith
  have hm2 : (n : ℝ) ≤ 2 * m := by linarith
  have hmA : ∀ i, m ≤ #(A i) := by
    intro i
    have h := hA_card i
    have h16 : (1 : ℝ) ≤ n / (16 * r) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have e : (1 - r * δ) * n = n - n / (16 * r) := by
      rw [mul_comm (r : ℝ) δ, hδr]
      field_simp
    have e2 : (n : ℝ) / (8 * r) = 2 * (n / (16 * r)) := by field_simp; ring
    have : (m : ℝ) ≤ #(A i) := by linarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hm8 : 8 * r ^ 2 ≤ m := by
    have : 8 * (r : ℝ) ^ 2 ≤ m := by nlinarith
    exact_mod_cast this
  -- the sets `U_i` and `U`
  have hUex : ∀ i, ∃ Ui : Finset V, {vK i} ⊆ Ui ∧ Ui ⊆ A i ∧ #Ui = m := fun i =>
    exists_subsuperset_card_eq (singleton_subset_iff.2 (hvA i)) (by simpa using hm1) (hmA i)
  choose Ui hUi using hUex
  have hUi_part : ∀ i, ∀ x ∈ Ui i, part x = i := fun i x hx => by
    simpa [P] using hA_sub i ((hUi i).2.1 hx)
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = univ.biUnion Ui := ⟨_, rfl⟩
  have hmemU : ∀ x, x ∈ U ↔ x ∈ Ui (part x) := by
    intro x
    rw [hU, mem_biUnion]
    constructor
    · rintro ⟨i, _, hx⟩
      rwa [hUi_part i x hx]
    · intro hx
      exact ⟨part x, mem_univ _, hx⟩
  have hUfilter : ∀ j, ({x ∈ U | part x = j} : Finset V) = Ui j := by
    intro j
    ext x
    rw [mem_filter, hmemU]
    constructor
    · rintro ⟨hx, rfl⟩
      exact hx
    · intro hx
      rw [hUi_part j x hx]
      exact ⟨hx, rfl⟩
  have hKU : K ⊆ U := by
    intro x hx
    rw [hmemU, hKuniq x hx, (hvK (part x)).2]
    exact (hUi (part x)).1 (mem_singleton_self _)
  have hUadj : ∀ x ∈ U, ∀ l, l ≠ part x → G.Adj (vK l) x := by
    intro x hx l hl
    exact hA_adj (part x) x ((hUi (part x)).2.1 ((hmemU x).1 hx)) l hl
  have hUcard : #U = r * m := by
    rw [hU, card_biUnion]
    · rw [sum_congr rfl fun i _ => (hUi i).2.2, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro x hxi hxj
      exact hij ((hUi_part i x hxi).symm.trans (hUi_part j x hxj))
  have hUcardR : (#U : ℝ) = r * m := by exact_mod_cast hUcard
  have hUpos : (0 : ℝ) < #U := by rw [hUcardR]; positivity
  -- Lemma 5.3 in `G` with the set `U`
  have hD8 : Dense G part n (1 / (8 * (r : ℝ) ^ 2)) := hD.mono (by
    rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  have hn8 : 8 * r ^ 2 ≤ n := le_trans (Nat.mul_le_mul_right _ (by norm_num)) hn
  have hrich : ∀ j, NeighbourRich G part j {x ∈ U | part x = j} := by
    intro j
    rw [hUfilter j]
    refine ⟨hUi_part j, fun X hX hXr => ?_⟩
    have hext := card_ext_ge hD X j hX
    have hextsub : ext G part X j ⊆ P part j := filter_subset _ _
    have hbad : ({y ∈ Ui j | ¬ ∀ x ∈ X, G.Adj x y} : Finset V) ⊆ P part j \ ext G part X j := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      exact mem_sdiff.2 ⟨hA_sub j ((hUi j).2.1 hy1), fun h => hy2 (mem_filter.1 h).2⟩
    have hsplit := card_filter_add_card_filter_not (s := Ui j)
      (fun y => ∀ x ∈ X, G.Adj x y)
    have h1 : (#({y ∈ Ui j | ¬ ∀ x ∈ X, G.Adj x y} : Finset V) : ℝ) ≤ n / (16 * r) := by
      have := card_le_card hbad
      rw [card_sdiff_of_subset hextsub, hD.card_part] at this
      have h2 : ((#({y ∈ Ui j | ¬ ∀ x ∈ X, G.Adj x y} : Finset V) : ℕ) : ℝ) ≤
          ((n - #(ext G part X j) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by
        have := card_le_card hextsub
        rwa [hD.card_part] at this)] at h2
      have hXR : (#X : ℝ) ≤ r := by exact_mod_cast hXr
      have e : (n : ℝ) / (16 * r) = r * δ * n := by
        rw [mul_comm (r : ℝ) δ, hδr]
        ring
      nlinarith [mul_le_mul_of_nonneg_right hXR (mul_nonneg hδ0 hn'.le)]
    have h3 : (#(Ui j) : ℝ) = #({y ∈ Ui j | ∀ x ∈ X, G.Adj x y} : Finset V) +
        #({y ∈ Ui j | ¬ ∀ x ∈ X, G.Adj x y} : Finset V) := by exact_mod_cast hsplit.symm
    have h4 : (n : ℝ) / (16 * r) ≤ m / 2 := by
      have e2 : (n : ℝ) / (8 * r) = 2 * (n / (16 * r)) := by field_simp; ring
      nlinarith
    have h5 : (#(Ui j) : ℝ) = m := by exact_mod_cast (hUi j).2.2
    have : (#(Ui j) : ℝ) ≤ 2 * #({y ∈ Ui j | ∀ x ∈ X, G.Adj x y} : Finset V) := by linarith
    exact_mod_cast this
  have hWcardU : ∀ j, r * #{x ∈ U | part x = j} = #U := by
    intro j
    rw [hUfilter j, (hUi j).2.2, hUcard]
  have hUne : U.Nonempty := ⟨x0, hKU hx0⟩
  obtain ⟨ψ, hψ0, hI1, hI2, hI3, -⟩ := move_all hD8 hr hn8 hz hrich hWcardU hUne
  -- the corrections left inside `U`
  let z1 : V → V → ℝ := fun p q => z p q - load r G ψ p q
  let zv1 : V → ℝ := fun v => zv v - vload r G ψ v
  have hz1_off : ∀ p q, G.Adj p q → ¬ (p ∈ U ∧ q ∈ U) → z1 p q = 0 := by
    intro p q hpq h
    simp only [z1]
    rw [hI1 p q hpq h, sub_self]
  have hz1_bd : ∀ p q, G.Adj p q → |z1 p q| ≤ 25 := by
    intro p q hpq
    by_cases h : p ∈ U ∧ q ∈ U
    · have h1 := hI2 p q hpq h.1 h.2
      have h2 : 12 * (n : ℝ) ^ 2 * r ^ 2 / #U ^ 2 ≤ 24 := by
        rw [hUcardR, div_le_iff₀ (by positivity)]
        have hnm : (n : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by nlinarith [hm_big]
        nlinarith [mul_le_mul_of_nonneg_left hnm (sq_nonneg (r : ℝ))]
      simp only [z1]
      refine (abs_sub _ _).trans ?_
      linarith [hz.abs_le p q hpq]
    · rw [hz1_off p q hpq h, abs_zero]
      norm_num
  have hz1_symm : ∀ p q, z1 p q = z1 q p := by
    intro p q
    simp only [z1]
    rw [hz.symm, load_comm]
  have hz1_sum : ∀ v i, i ≠ part v → ∑ u ∈ nbrIn G part v i, z1 v u = zv1 v := by
    intro v i hi
    simp only [z1, zv1]
    rw [sum_sub_distrib, hz.sum_eq v i hi, sum_load_nbrIn hG ψ hi]
  have hzv1_zero : ∀ i, ∑ v ∈ P part i, zv1 v = 0 := by
    intro i
    simp only [zv1]
    rw [sum_sub_distrib, hzero i, sum_vload_part hG ψ i, hψ0, sub_zero]
  -- the induced graph on `U`
  let G' := indG G U
  let part' : {x // x ∈ U} → Fin r := fun a => part a.1
  have hG' : IsPartite G' part' := fun a b h => hG a.1 b.1 h
  have hliftP : ∀ i, liftF U (P part' i) = Ui i := by
    intro i
    ext x
    rw [mem_liftF]
    constructor
    · rintro ⟨hxU, hx⟩
      have : part x = i := by simpa [P, part'] using hx
      rw [← this]
      exact (hmemU x).1 hxU
    · intro hx
      exact ⟨(hmemU x).2 (by rw [hUi_part i x hx]; exact hx), by
        simp [P, part', hUi_part i x hx]⟩
  have hliftN : ∀ (a : {x // x ∈ U}) j, liftF U (nbrIn G' part' a j) =
      Ui j ∩ nbrIn G part a.1 j := by
    intro a j
    ext x
    rw [mem_liftF, mem_inter, mem_nbrIn_iff]
    constructor
    · rintro ⟨hxU, hx⟩
      have hx' := mem_nbrIn_iff.1 hx
      have hxj : part x = j := hx'.2
      refine ⟨?_, hx'.1, hxj⟩
      rw [← hxj]
      exact (hmemU x).1 hxU
    · rintro ⟨hxUi, hadj, hxj⟩
      refine ⟨(hmemU x).2 (by rw [hxj]; exact hxUi), mem_nbrIn_iff.2 ⟨hadj, hxj⟩⟩
  have hD' : Dense G' part' m (1 / (8 * (r : ℝ) ^ 2)) := by
   refine ⟨hG', fun i => by rw [← card_liftF, hliftP i, (hUi i).2.2], fun a j hj => ?_, by positivity⟩
   · 
      rw [← card_liftF, hliftN a j]
      have hb := card_sdiff_nbrIn_le hD a.1 j hj
      have hsub : Ui j \ nbrIn G part a.1 j ⊆ P part j \ nbrIn G part a.1 j :=
        sdiff_subset_sdiff (hA_sub j |>.trans' (hUi j).2.1) le_rfl
      have hsplit := card_sdiff_add_card_inter (Ui j) (nbrIn G part a.1 j)
      have h1 : (#(Ui j \ nbrIn G part a.1 j) : ℝ) ≤ δ * n :=
        le_trans (by exact_mod_cast card_le_card hsub) hb
      have h2 : (#(Ui j) : ℝ) = #(Ui j \ nbrIn G part a.1 j) + #(Ui j ∩ nbrIn G part a.1 j) := by
        exact_mod_cast hsplit.symm
      have h3 : (#(Ui j) : ℝ) = m := by exact_mod_cast (hUi j).2.2
      have h4 : δ * n ≤ 1 / (8 * (r : ℝ) ^ 2) * m := by
        rw [hδn, div_le_iff₀ (by positivity)]
        have e : 1 / (8 * (r : ℝ) ^ 2) * m * (16 * r ^ 2) = 2 * m := by
          field_simp
          ring
        rw [e]
        exact hm2
      nlinarith
  have hcorr2 : Corrections G' part' (fun a => zv1 a.1 / 25) (fun a b => z1 a.1 b.1 / 25) := by
    refine ⟨fun a b => by rw [hz1_symm], fun a b hab => ?_, fun a i hi => ?_⟩
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 25), div_le_one (by norm_num)]
      exact hz1_bd a.1 b.1 hab
    · rw [← sum_div]
      congr 1
      have e : ∑ b ∈ nbrIn G' part' a i, z1 a.1 b.1 =
          ∑ u ∈ liftF U (nbrIn G' part' a i), z1 a.1 u := by
        rw [liftF, sum_map]
        rfl
      rw [e, hliftN a i, ← hz1_sum a.1 i hi]
      refine sum_subset inter_subset_right fun u hu hnot => ?_
      have hadj := (mem_nbrIn_iff.1 hu).1
      refine hz1_off a.1 u hadj fun h => hnot (mem_inter.2 ⟨?_, hu⟩)
      have := (hmemU u).1 h.2
      rwa [(mem_nbrIn_iff.1 hu).2] at this
  -- Lemma 5.3 in `G[U]` with the set `K`
  obtain ⟨W', hW'⟩ : ∃ W' : Finset {x // x ∈ U}, W' = restrF U K := ⟨_, rfl⟩
  have hW'part : ∀ j, ({a ∈ W' | part' a = j} : Finset {x // x ∈ U}) =
      {⟨vK j, hKU (hvK j).1⟩} := by
    intro j
    ext a
    rw [mem_filter, hW', mem_restrF, mem_singleton]
    constructor
    · rintro ⟨haK, haj⟩
      apply Subtype.ext
      rw [hKuniq a.1 haK]
      exact congrArg vK haj
    · rintro rfl
      exact ⟨(hvK j).1, (hvK j).2⟩
  have hrich2 : ∀ j, NeighbourRich G' part' j {a ∈ W' | part' a = j} := by
    intro j
    rw [hW'part j]
    refine ⟨fun x hx => by rw [mem_singleton.1 hx]; exact (hvK j).2, fun X hX _ => ?_⟩
    have : ({y ∈ ({⟨vK j, hKU (hvK j).1⟩} : Finset {x // x ∈ U}) | ∀ x ∈ X, G'.Adj x y} :
        Finset {x // x ∈ U}) = {⟨vK j, hKU (hvK j).1⟩} := by
      refine filter_true_of_mem fun y hy x hx => ?_
      rw [mem_singleton.1 hy]
      exact (hUadj x.1 x.2 j (Ne.symm (hX x hx))).symm
    rw [this, card_singleton]
    norm_num
  have hW'card : #W' = r := by
    rw [hW', card_restrF hKU, hKr]
  have hWcard2 : ∀ j, r * #{a ∈ W' | part' a = j} = #W' := by
    intro j
    rw [hW'part j, card_singleton, mul_one, hW'card]
  have hW'ne : W'.Nonempty := ⟨⟨x0, hKU hx0⟩, by rw [hW', mem_restrF]; exact hx0⟩
  obtain ⟨ψ', hψ'0, hJ1, -, -, hJ3⟩ := move_all hD' hr hm8 hcorr2 hrich2 hWcard2 hW'ne
  -- the weighting
  let φ' : Finset V → ℝ := extW ((25 : ℝ) • ψ')
  have hφ'load : ∀ p q, G.Adj p q → (p ∈ U ∧ q ∈ U) → ¬ (p ∈ K ∧ q ∈ K) →
      load r G φ' p q = z1 p q := by
    intro p q hpq hpqU hpqK
    simp only [φ']
    rw [load_extW _ hpqU.1 hpqU.2, load_smul, hJ1 ⟨p, hpqU.1⟩ ⟨q, hpqU.2⟩ hpq]
    · ring
    · rw [hW', mem_restrF, mem_restrF]
      exact hpqK
  have hφ'total : total r G φ' = 0 := by
    simp only [φ']
    rw [total_extW, total_smul, hψ'0, mul_zero]
  refine ⟨ψ + φ', fun p q hpq => ?_, fun K' hK' => ?_⟩
  · -- H1
    rw [load_add]
    by_cases hpqU : p ∈ U ∧ q ∈ U
    · by_cases hpqK : p ∈ K ∧ q ∈ K
      · -- the edges of `K`: the corrections cancel
        let z3 : V → V → ℝ := fun u v => z1 u v - load r G φ' u v
        have hz3 : ∀ u v, G.Adj u v → ¬ (u ∈ K ∧ v ∈ K) → z3 u v = 0 := by
          intro u v huv h
          simp only [z3]
          by_cases huvU : u ∈ U ∧ v ∈ U
          · rw [hφ'load u v huv huvU h, sub_self]
          · rw [hz1_off u v huv huvU]
            simp only [φ']
            rw [load_extW_of_not_mem _ huvU, sub_self]
        set i := part p with hi
        set j := part q with hj
        have hij : i ≠ j := hG p q hpq
        have hsum : ∑ u ∈ P part i, ∑ v ∈ nbrIn G part u j, z3 u v = 0 := by
          have e : ∀ u ∈ P part i, ∑ v ∈ nbrIn G part u j, z3 u v = zv1 u - vload r G φ' u := by
            intro u hu
            have hju : j ≠ part u := by
              have : part u = i := by simpa [P] using hu
              rw [this]
              exact hij.symm
            simp only [z3]
            rw [sum_sub_distrib, hz1_sum u j hju, sum_load_nbrIn hG φ' hju]
          rw [sum_congr rfl e, sum_sub_distrib, hzv1_zero i, sum_vload_part hG φ' i, hφ'total,
            sub_zero]
        have hp_mem : p ∈ P part i := by simp [P, hi]
        have hq_mem : q ∈ nbrIn G part p j := mem_nbrIn_iff.2 ⟨hpq, rfl⟩
        rw [sum_eq_single_of_mem p hp_mem, sum_eq_single_of_mem q hq_mem] at hsum
        · have : z1 p q = load r G φ' p q := by
            have := hsum
            simp only [z3] at this
            linarith
          simp only [z1] at this
          linarith
        · intro v hv hvq
          refine hz3 p v (mem_nbrIn_iff.1 hv).1 fun h => hvq ?_
          rw [hKuniq v h.2, hKuniq q hpqK.2, (mem_nbrIn_iff.1 hv).2]
        · intro u hu hup
          refine sum_eq_zero fun v hv => hz3 u v (mem_nbrIn_iff.1 hv).1 fun h => hup ?_
          have hui : part u = i := by simpa [P] using hu
          rw [hKuniq u h.1, hKuniq p hpqK.1, hui]
      · rw [hφ'load p q hpq hpqU hpqK]
        simp only [z1]
        ring
    · rw [hI1 p q hpq hpqU]
      simp only [φ']
      rw [load_extW_of_not_mem _ hpqU, add_zero]
  · -- H2
    have hψK : |ψ K'| ≤ 135 * n ^ 2 * r ^ 2 / k G part univ := by
      refine hI3 K' hK' ?_
      have : (n : ℝ) * r ≤ 2 * #U := by rw [hUcardR]; nlinarith
      exact_mod_cast this
    -- the number of cliques of `G[U]`
    have hk' : k G part univ / 2 ≤ (k G' part' univ : ℝ) := by
      have hkG' : (k G' part' univ : ℝ) = #{K ∈ G.cliqueFinset r | K ⊆ U} := by
        rw [k, cl_univ hG', card_cliqueFinset_indG]
      have hsplit := card_filter_add_card_filter_not (s := G.cliqueFinset r)
        (fun K => K ⊆ U)
      have hbad : ({K ∈ G.cliqueFinset r | ¬ K ⊆ U} : Finset (Finset V)) ⊆
          Uᶜ.biUnion fun x => {K ∈ G.cliqueFinset r | x ∈ K} := by
        intro K₁ hK₁
        obtain ⟨hK₁C, hK₁U⟩ := mem_filter.1 hK₁
        obtain ⟨x, hx, hxU⟩ := not_subset.1 hK₁U
        exact mem_biUnion.2 ⟨x, mem_compl.2 hxU, mem_filter.2 ⟨hK₁C, hx⟩⟩
      have hbadR : (#({K ∈ G.cliqueFinset r | ¬ K ⊆ U} : Finset (Finset V)) : ℝ) ≤
          (#Uᶜ : ℝ) * (2 * ((k G part univ : ℝ) / n)) := by
        calc (#({K ∈ G.cliqueFinset r | ¬ K ⊆ U} : Finset (Finset V)) : ℝ)
            ≤ ∑ x ∈ Uᶜ, (zVert r G x : ℝ) := by
              exact_mod_cast (card_le_card hbad).trans card_biUnion_le
          _ ≤ ∑ _x ∈ Uᶜ, 2 * ((k G part univ : ℝ) / n) :=
              sum_le_sum fun x _ => zVert_le_of_dense hD hr hδ8 hδ9 x
          _ = (#Uᶜ : ℝ) * (2 * ((k G part univ : ℝ) / n)) := by rw [sum_const, nsmul_eq_mul]
      have hUc : (#Uᶜ : ℝ) ≤ n / 8 := by
        rw [card_compl, hD.card_univ]
        have : (((r * n - #U) : ℕ) : ℝ) = r * n - r * m := by
          rw [Nat.cast_sub (by rw [hUcard]; exact Nat.mul_le_mul_left _ hm_le), hUcardR]
          push_cast
          ring
        rw [this]
        have e : (r : ℝ) * (n / (8 * r)) = n / 8 := by field_simp
        nlinarith
      have hC : (#(G.cliqueFinset r) : ℝ) = k G part univ := by rw [k, cl_univ hG]
      have hsplitR : (#(G.cliqueFinset r) : ℝ) = #({K ∈ G.cliqueFinset r | K ⊆ U} :
          Finset (Finset V)) + #({K ∈ G.cliqueFinset r | ¬ K ⊆ U} : Finset (Finset V)) := by
        exact_mod_cast hsplit.symm
      have h2 : (#Uᶜ : ℝ) * (2 * ((k G part univ : ℝ) / n)) ≤ (k G part univ : ℝ) / 4 := by
        calc (#Uᶜ : ℝ) * (2 * (k G part univ / n)) ≤ n / 8 * (2 * (k G part univ / n)) :=
              mul_le_mul_of_nonneg_right hUc (by positivity)
          _ = k G part univ / 4 := by field_simp; ring
      rw [hkG']
      linarith
    have hk'pos : (0 : ℝ) < k G' part' univ := by linarith
    -- comparing the bounds in `G[U]` with those in `G`
    have hcmp : ∀ X X' : ℝ, 0 ≤ X → X ≤ X' → X / k G' part' univ ≤ 2 * X' / k G part univ := by
      intro X X' hX hXX'
      rw [div_le_div_iff₀ hk'pos hk]
      nlinarith
    obtain ⟨a, ha⟩ : ∃ a : ℕ, a = #(K' ∩ K) := ⟨_, rfl⟩
    have hφ'K : |φ' K'| ≤ 25 * (if a = 0 then (30 : ℝ) * n ^ 2 * r ^ 2 / k G part univ
        else if a = 1 then 102 * n ^ 3 * r / k G part univ
        else 90 * n ^ 4 * a ^ 2 / k G part univ) := by
      have hb0 : (0 : ℝ) ≤ if a = 0 then (30 : ℝ) * n ^ 2 * r ^ 2 / k G part univ
          else if a = 1 then 102 * n ^ 3 * r / k G part univ
          else 90 * n ^ 4 * a ^ 2 / k G part univ := by
        split_ifs
        · exact div_nonneg (by positivity) (Nat.cast_nonneg _)
        · exact div_nonneg (by positivity) (Nat.cast_nonneg _)
        · exact div_nonneg (by positivity) (Nat.cast_nonneg _)
      simp only [φ', extW]
      by_cases hK'U : K' ⊆ U
      · rw [if_pos hK'U, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 25)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hT : restrF U K' ∈ G'.cliqueFinset r := mem_cliqueFinset_indG.2
          (by rwa [liftF_restrF hK'U])
        have hW'm : #W' ≤ m := by rw [hW'card]; nlinarith
        refine (hJ3 _ hT hW'm).trans ?_
        have hinter : #(restrF U K' ∩ W') = a := by
          have e : restrF U K' ∩ W' = restrF U (K' ∩ K) := by
            ext b
            rw [mem_inter, hW', mem_restrF, mem_restrF, mem_restrF, mem_inter]
          rw [e, card_restrF (inter_subset_left.trans hK'U), ha]
        unfold moveAllBound
        rw [hinter, hW'card]
        split_ifs with h0 h1
        · have := hcmp (15 * m ^ 2 * r ^ 2) (15 * n ^ 2 * r ^ 2) (by positivity) (by gcongr)
          exact this.trans (le_of_eq (by ring))
        · have e : 51 * (m : ℝ) ^ 3 * r ^ 2 / (r * k G' part' univ) =
              51 * m ^ 3 * r / k G' part' univ := by
            field_simp
          rw [e]
          have := hcmp (51 * m ^ 3 * r) (51 * n ^ 3 * r) (by positivity) (by gcongr)
          exact this.trans (le_of_eq (by ring))
        · have e : 45 * (m : ℝ) ^ 4 * r ^ 2 * (a : ℝ) ^ 2 / ((r : ℝ) ^ 2 * k G' part' univ) =
              45 * m ^ 4 * a ^ 2 / k G' part' univ := by
            field_simp
          rw [e]
          have := hcmp (45 * m ^ 4 * a ^ 2) (45 * n ^ 4 * a ^ 2) (by positivity) (by gcongr)
          exact this.trans (le_of_eq (by ring))
      · rw [if_neg hK'U, abs_zero]
        exact mul_nonneg (by norm_num) hb0
    -- the cases of `cliqueBound`
    have hsum : |(ψ + φ') K'| ≤ 135 * n ^ 2 * r ^ 2 / k G part univ + |φ' K'| := by
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (add_le_add hψK le_rfl)
    refine hsum.trans ?_
    have hrn : (r : ℝ) ≤ n := by nlinarith
    unfold cliqueBound
    rw [← ha]
    split_ifs at hφ'K ⊢ with h0 h1
    · have e : 135 * (n : ℝ) ^ 2 * r ^ 2 / k G part univ + 25 * (30 * n ^ 2 * r ^ 2 /
          k G part univ) = 885 * n ^ 2 * r ^ 2 / k G part univ := by ring
      have : 885 * (n : ℝ) ^ 2 * r ^ 2 / k G part univ ≤ 10 ^ 3 * n ^ 2 * r ^ 2 / k G part univ :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((n : ℝ) * r)]) hk.le
      linarith
    · have h135 : 135 * (n : ℝ) ^ 2 * r ^ 2 / k G part univ ≤ 135 * n ^ 3 * r / k G part univ :=
        div_le_div_of_nonneg_right (by
          have : (n : ℝ) ^ 2 * r ^ 2 ≤ n ^ 3 * r := by
            have : (n : ℝ) ^ 2 * r * r ≤ n ^ 2 * r * n :=
              mul_le_mul_of_nonneg_left hrn (by positivity)
            nlinarith
          linarith) hk.le
      have e : 135 * (n : ℝ) ^ 3 * r / k G part univ + 25 * (102 * n ^ 3 * r / k G part univ) =
          2685 * n ^ 3 * r / k G part univ := by ring
      have : 2685 * (n : ℝ) ^ 3 * r / k G part univ ≤ 10 ^ 4 * n ^ 3 * r / k G part univ :=
        div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hn'.le 3]) hk.le
      linarith
    · have ha1 : (1 : ℝ) ≤ a := by
        have : 1 ≤ a := by omega
        exact_mod_cast this
      have h135 : 135 * (n : ℝ) ^ 2 * r ^ 2 / k G part univ ≤
          135 * n ^ 4 * a ^ 2 / k G part univ :=
        div_le_div_of_nonneg_right (by
          have h1 : (n : ℝ) ^ 2 * r ^ 2 ≤ n ^ 2 * n ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrn 2) (by positivity)
          have h2 : (n : ℝ) ^ 4 ≤ n ^ 4 * a ^ 2 := by
            have : (1 : ℝ) ≤ a ^ 2 := by nlinarith
            nlinarith [pow_nonneg hn'.le 4]
          nlinarith) hk.le
      have e : 135 * (n : ℝ) ^ 4 * a ^ 2 / k G part univ + 25 * (90 * n ^ 4 * a ^ 2 /
          k G part univ) = 2385 * n ^ 4 * a ^ 2 / k G part univ := by ring
      have : 2385 * (n : ℝ) ^ 4 * a ^ 2 / k G part univ ≤
          10 ^ 4 * n ^ 4 * a ^ 2 / (4 * k G part univ) := by
        rw [div_le_div_iff₀ hk (by positivity)]
        nlinarith [mul_nonneg (pow_nonneg hn'.le 4) (sq_nonneg (a : ℝ)), hk]
      linarith
end Montgomery
