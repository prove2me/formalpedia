-- Prove2me | solution 1 for FeasibleBasesHC.Structure.Supplement.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:59:41.871131+00:00
-- url     : https://prove2.me/submissions/36b249ed-2fd7-49ed-95c3-c74c043ae0bc

import Mathlib
import Definitions.hex_ff.hex_89.Def_FeasibleBasesHC_Structure_Supplement_Counts

open FeasibleBasesHC
open FeasibleBasesHC.Structure
open FeasibleBasesHC.Structure.Supplement
set_option maxHeartbeats 0

theorem solution {n : ℕ} [NeZero n] (k : ℕ)
    (hn : n = 2 * k + 1) (q : Quadruple n) :
    q.Feasible ↔
      (q.U.card = k - 1 ∧ q.L.card = k) ∧
      q.pi q.s ∈ q.U ∧ q.s - 1 ∈ R n ∧ IsIStar q (-1) := by
          exact (by
        set_option maxHeartbeats 4000000 in
          · have hcardpart : q.L.card + q.U.card = n - 2 := by
              have h := congrArg Finset.card q.partition
              rw [Finset.card_union_of_disjoint q.disjoint] at h
              rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                Finset.card_pair (Ne.symm q.s_ne_root)]
            have hflow : ∀ (G : Digraph n) (x : Fin n × Fin n → ℝ),
                ∑ i, outflow G x i = ∑ i, inflow G x i := by
              intro G x
              unfold outflow inflow
              rw [Finset.sum_fiberwise G.E (fun e => e.1) x, Finset.sum_fiberwise G.E (fun e => e.2) x]
            have hys : ∀ (G : Digraph n) (beta : ℝ) (x : Fin n × Fin n → ℝ) (y : Fin n → ℝ),
                WHCore G beta x y → (∀ i ∈ q.L, y i = 0) → (∀ i ∈ q.U, y i = beta - beta ^ (n - 1)) →
                (1 - beta) * (1 + (n - 1 : ℝ) * beta ^ (n - 1) + q.U.card * (beta - beta ^ (n - 1))
                  + y q.s) = 1 - beta ^ n := by
              intro G beta x y hc hL hU
              obtain ⟨-, hy0, hbal, hout⟩ := hc
              have h1 : ∑ i, (outflow G x i - beta * inflow G x i) = 1 - beta ^ n := by
                rw [Finset.sum_congr rfl (fun i _ => hbal i)]
                simp
              have h2 : ∑ i, outflow G x i = 1 + (n - 1 : ℝ) * beta ^ (n - 1)
                  + q.U.card * (beta - beta ^ (n - 1)) + y q.s := by
                have : ∀ i, outflow G x i = (if i = 0 then 1 else beta ^ (n - 1)) + (if i = 0 then 0 else y i) := by
                  intro i; have := hout i; linarith
                rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
                have hA : ∑ i : Fin n, (if i = 0 then (1:ℝ) else beta ^ (n - 1)) = 1 + (n - 1 : ℝ) * beta ^ (n - 1) := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
                  rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))]
                  simp only [if_true, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  have : 1 ≤ n := NeZero.one_le
                  push_cast [this]; ring
                have hB : ∑ i : Fin n, (if i = 0 then (0:ℝ) else y i) = q.U.card * (beta - beta ^ (n - 1)) + y q.s := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
                  rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))]
                  have hpart : Finset.univ.erase (0 : Fin n) = (q.L ∪ q.U) ∪ {q.s} := by
                    rw [q.partition]; ext i; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                    by_cases h : i = q.s <;> simp [h, q.s_ne_root]
                  have hdisj : Disjoint (q.L ∪ q.U) {q.s} := by
                    rw [q.partition]; simp
                  rw [hpart, Finset.sum_union hdisj, Finset.sum_union q.disjoint,
                    Finset.sum_congr rfl hL, Finset.sum_congr rfl hU]
                  simp; ring
                rw [hA, hB]; ring
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hflow G x] at h1
              rw [← h2]; linarith
            have hk2 : 2 ≤ k := by
              by_contra hk
              have hk' : k = 0 ∨ k = 1 := by omega
              have key : ∀ (s : Fin 3), s ≠ 0 → ∀ (pi : Equiv.Perm (Fin 3)),
                  (∀ i, pi i ≠ i) → (∀ i, pi i = i + 1 ↔ i = s - 1) → False := by decide
              rcases q with ⟨s, pi, L, U, hs0, hfp, hsucc, -, -⟩
              rcases hk' with rfl | rfl
              · subst hn
                exact hs0 (Fin.ext (by have := s.isLt; simp at this ⊢))
              · subst hn
                exact key s hs0 pi hfp hsucc
            have hone : (1 : Fin n) ≠ 0 := by
              intro h
              have := congrArg Fin.val h
              rw [Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega)] at this
              exact one_ne_zero this
            have hloop : ∀ i, (i, i) ∉ q.arcs := by
              intro i hi
              simp [Quadruple.arcs] at hi
              rcases hi with h | ⟨h1, h2⟩
              · exact q.fixedPointFree i h
              · have h3 : q.pi (i-1) = (i-1) + 1 := by rw [sub_add_cancel]; exact h2
                have h4 := (q.successor_iff (i-1)).1 h3
                exact h1 (sub_left_injective h4)
            have hcardA : q.arcs.card = 2 * n - 1 := by
              unfold Quadruple.arcs
              rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              · omega
              · intro i j h; simpa using congrArg Prod.fst h
              · intro i j h; simpa using congrArg Prod.fst h
              · rw [Finset.disjoint_left]
                intro e he he'
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase] at he he'
                obtain ⟨i, rfl⟩ := he
                obtain ⟨j, -, hj⟩ := he'
                simp only [Prod.mk.injEq] at hj
                obtain ⟨rfl, h2⟩ := hj
                have := q.pi.injective h2
                apply hone
                have h3 : j - 1 + 1 = j := sub_add_cancel j 1
                rw [this] at h3
                exact (add_eq_left.1 h3)
            have hshape : ∀ G : Digraph n, q.arcs ⊆ G.E → Basis.Shape G q.basis := by
              intro G hsub
              have hsLU : q.s ∉ q.L ∧ q.s ∉ q.U := by
                have : q.s ∉ q.L ∪ q.U := by rw [q.partition]; simp
                simpa using this
              refine ⟨hsub, ?_, ?_, ?_, q.disjoint, ?_⟩
              · show {q.s} ∪ q.L ∪ q.U = Finset.univ.erase 0
                rw [Finset.union_assoc, q.partition]
                ext i; by_cases h : i = q.s <;> simp [h, q.s_ne_root]
              · show Disjoint {q.s} q.L
                simpa using hsLU.1
              · show Disjoint {q.s} q.U
                simpa using hsLU.2
              · show (q.arcs.image Sum.inl ∪ ({q.s} : Finset (Fin n)).image Sum.inr).card = 2 * n
                rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
                  Finset.card_image_of_injective _ Sum.inr_injective, hcardA, Finset.card_singleton]
                · omega
                · rw [Finset.disjoint_left]; intro e he he'
                  simp at he he'
                  obtain ⟨a, b, -, rfl⟩ := he
                  simp at he'
            have hmp3 : ∀ G : Digraph n, q.arcs ⊆ G.E → q.basis ∈ GamUlt G →
                (q.U.card = k - 1 ∧ q.L.card = k) ∧ q.pi q.s ∈ q.U ∧ q.s - 1 ∈ R n := by
              intro G hsub hult
              clear hcardA hshape hloop hone
              have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
              have hΔgen : ∀ b : ℝ, 0 < b → b < 1 → 1 - 1 / (4 * (k:ℝ)^3) < b → 0 < (k:ℝ) * b + k * b ^ (2*k) - ∑ i ∈ Finset.range (2*k), b ^ (i+1) ∧
                  (k:ℝ) * b + k * b ^ (2*k) - ∑ i ∈ Finset.range (2*k), b ^ (i+1) < b * (1 - b) := by
                  intro b hb0 hb1 hbδ
                  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk2
                  have hpair : ∑ i ∈ Finset.range (2*k), b ^ (i+1) = ∑ i ∈ Finset.range k, (b^(i+1) + b^(2*k-i)) := by
                    rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
                    congr 1
                    rw [← Finset.sum_range_reflect]
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [Finset.mem_range] at hi
                    congr 1; omega
                  have hD : (k:ℝ) * b + k * b ^ (2*k) - ∑ i ∈ Finset.range (2*k), b ^ (i+1)
                      = ∑ i ∈ Finset.range k, (1 - b^i) * (b - b^(2*k-i)) := by
                    rw [hpair]
                    have : ∀ i ∈ Finset.range k, (1 - b^i) * (b - b^(2*k-i)) = (b + b^(2*k)) - (b^(i+1) + b^(2*k-i)) := by
                      intro i hi
                      rw [Finset.mem_range] at hi
                      have : b^i * b^(2*k-i) = b^(2*k) := by rw [← pow_add]; congr 1; omega
                      rw [pow_succ]; linear_combination this
                    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib]
                    simp
                  rw [hD]
                  have hterm0 : ∀ i ∈ Finset.range k, 0 ≤ (1 - b^i) * (b - b^(2*k-i)) := by
                    intro i hi
                    rw [Finset.mem_range] at hi
                    apply mul_nonneg
                    · linarith [pow_le_one₀ hb0.le hb1.le (n := i)]
                    · have : b^(2*k-i) ≤ b^1 := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
                      linarith [pow_one b]
                  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk2
                  constructor
                  · apply lt_of_lt_of_le _ (Finset.single_le_sum hterm0 (Finset.mem_range.2 (by omega : 1 < k)))
                    apply mul_pos
                    · simp; linarith
                    · have : b^(2*k-1) ≤ b^2 := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
                      nlinarith
                  · have hbern : ∀ m : ℕ, 1 - (m:ℝ) * (1 - b) ≤ b^m := by
                      intro m
                      have := one_add_mul_le_pow (a := b - 1) (by linarith) m
                      simp at this; linarith
                    have hup : ∀ i ∈ Finset.range k, (1 - b^i) * (b - b^(2*k-i)) ≤ (k * (1-b)) * (2 * k * (1-b)) := by
                      intro i hi
                      rw [Finset.mem_range] at hi
                      apply mul_le_mul
                      · have := hbern i
                        have : (i:ℝ) ≤ k := by exact_mod_cast hi.le
                        nlinarith
                      · have h1 := hbern (2*k)
                        have h2 : b^(2*k) ≤ b^(2*k-i) := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
                        push_cast at h1
                        linarith
                      · have : b^(2*k-i) ≤ b^1 := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
                        linarith [pow_one b]
                      · have : (0:ℝ) ≤ k := by positivity
                        nlinarith
                    have hs := Finset.sum_le_sum hup
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
                    have hk3 : (0:ℝ) < k^3 := by positivity
                    have h1b : 1 - b < 1 / (4 * (k:ℝ)^3) := by linarith
                    have : (k:ℝ)^3 * (1 - b) < 1/4 := by
                      rw [lt_div_iff₀ (by positivity)] at h1b; nlinarith
                    have hb12 : (1:ℝ)/2 < b := by
                      have : 1 / (4 * (k:ℝ)^3) ≤ 1/2 := by
                        have h8 : (2:ℝ)^3 ≤ (k:ℝ)^3 := pow_le_pow_left₀ (by norm_num) hkR 3
                        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
                      linarith
                    calc _ ≤ (k:ℝ) * ((k * (1-b)) * (2 * k * (1-b))) := hs
                      _ = 2 * ((k:ℝ)^3 * (1 - b)) * (1 - b) := by ring
                      _ < b * (1 - b) := by nlinarith
              have hδ : (0:ℝ) < 1 / (4 * (k:ℝ)^3) := by positivity
              have hev : ∀ᶠ beta : ℝ in nhdsWithin (1:ℝ) (Set.Iio 1), 1 - 1 / (4 * (k:ℝ)^3) < beta :=
                eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioi.mem_nhds (by show (1:ℝ) - _ < 1; linarith))
              have hult' : ∀ᶠ beta : ℝ in nhdsWithin (1:ℝ) (Set.Iio 1), q.basis ∈ Gam G beta := hult
              obtain ⟨b, hGam, hbδ⟩ := (hult'.and hev).exists
              obtain ⟨hb0, hb1, x, y, ⟨hshape, hind, hcore, hxA, hyL, hyU⟩, ⟨-, hxnn, hybd⟩⟩ := hGam
              have hY := hys G b x y hcore hyL hyU
              obtain ⟨hxG, hy0, hbal, hout⟩ := hcore
              have hAeq : ∀ e, e ∉ q.arcs → x e = 0 := hxA
              have hmem : ∀ e, e ∈ q.arcs ↔ (∃ i, (i, q.pi i) = e) ∨ (∃ i, i ≠ q.s ∧ (i, q.pi (i-1)) = e) := by
                intro e; simp [Quadruple.arcs]
              have hpis1 : q.pi (q.s - 1) = q.s := by
                have := (q.successor_iff (q.s - 1)).2 rfl; rwa [sub_add_cancel] at this
              have F1 : outflow G x q.s = x (q.s, q.pi q.s) := by
                unfold outflow
                rw [Finset.sum_eq_single (q.s, q.pi q.s)]
                · intro e he hne
                  rw [Finset.mem_filter] at he
                  apply hAeq; rw [hmem]; rintro (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
                  · simp only at he; obtain ⟨-, rfl⟩ := he; exact hne rfl
                  · exact hi he.2
                · intro h; exfalso; apply h; rw [Finset.mem_filter]
                  exact ⟨hsub ((hmem _).2 (Or.inl ⟨_, rfl⟩)), rfl⟩
              have F2 : inflow G x q.s = x (q.s - 1, q.s) := by
                unfold inflow
                rw [Finset.sum_eq_single (q.s - 1, q.s)]
                · intro e he hne
                  rw [Finset.mem_filter] at he
                  apply hAeq; rw [hmem]; rintro (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
                  · have : i = q.s - 1 := q.pi.injective (he.2.trans hpis1.symm)
                    subst this; exact hne (by rw [hpis1])
                  · have : i - 1 = q.s - 1 := q.pi.injective (he.2.trans hpis1.symm)
                    exact hi (sub_left_injective this)
                · intro h; exfalso; apply h; rw [Finset.mem_filter]
                  refine ⟨hsub ((hmem _).2 (Or.inl ⟨q.s - 1, ?_⟩)), rfl⟩
                  rw [hpis1]
              have F3 : x (q.s, q.pi q.s) ≤ inflow G x (q.pi q.s) := by
                unfold inflow
                apply Finset.single_le_sum (f := x) (fun e he => hxnn e (Finset.mem_filter.1 he).1)
                rw [Finset.mem_filter]; exact ⟨hsub ((hmem _).2 (Or.inl ⟨_, rfl⟩)), rfl⟩
              have F4 : x (q.s - 1, q.s) ≤ outflow G x (q.s - 1) := by
                unfold outflow
                apply Finset.single_le_sum (f := x) (fun e he => hxnn e (Finset.mem_filter.1 he).1)
                rw [Finset.mem_filter]
                refine ⟨hsub ((hmem _).2 (Or.inl ⟨q.s - 1, ?_⟩)), rfl⟩
                rw [hpis1]
              have hn1 : n - 1 = 2 * k := by omega
              rw [hn1] at hY hyU hybd hout
              have hnR : (n:ℝ) = 2 * k + 1 := by rw [hn]; push_cast; ring
              have hbn : b ^ n = b ^ (2*k+1) := by rw [hn]
              rw [hnR, hbn] at hY
              have hcase : ∀ i : Fin n, i ≠ q.s → i = 0 ∨ i ∈ q.L ∨ i ∈ q.U := by
                intro i hi
                by_cases h0 : i = 0
                · exact Or.inl h0
                · right
                  have : i ∈ q.L ∪ q.U := by rw [q.partition]; simp [h0, hi]
                  simpa using this
              have hsLU : q.s ∉ q.L ∧ q.s ∉ q.U := by
                have : q.s ∉ q.L ∪ q.U := by rw [q.partition]; simp
                simpa using this
              have hYbd := hybd q.s q.s_ne_root
              have houtL : ∀ i ∈ q.L, outflow G x i = b ^ (2*k) := by
                intro i hi
                have h0 : i ≠ 0 := fun h => by
                  have : i ∈ q.L ∪ q.U := Finset.mem_union_left _ hi
                  rw [q.partition] at this; simp [h] at this
                have := hout i; simp [h0, hyL i hi] at this; linarith
              have houtU : ∀ i ∈ q.U, outflow G x i = b := by
                intro i hi
                have h0 : i ≠ 0 := fun h => by
                  have : i ∈ q.L ∪ q.U := Finset.mem_union_right _ hi
                  rw [q.partition] at this; simp [h] at this
                have := hout i; simp [h0, hyU i hi] at this; linarith
              have hout0 : outflow G x 0 = 1 := by have := hout 0; simpa using this
              have houts : outflow G x q.s = b ^ (2*k) + y q.s := by
                have := hout q.s; simp [q.s_ne_root] at this; linarith
              have hinL : ∀ i ∈ q.L, b * inflow G x i = b ^ (2*k) := by
                intro i hi
                have h0 : i ≠ 0 := fun h => by
                  have : i ∈ q.L ∪ q.U := Finset.mem_union_left _ hi
                  rw [q.partition] at this; simp [h] at this
                have := hbal i; simp [h0] at this; linarith [houtL i hi]
              have hinU : ∀ i ∈ q.U, inflow G x i = 1 := by
                intro i hi
                have h0 : i ≠ 0 := fun h => by
                  have : i ∈ q.L ∪ q.U := Finset.mem_union_right _ hi
                  rw [q.partition] at this; simp [h] at this
                have := hbal i; simp [h0] at this
                have h2 : b * (inflow G x i - 1) = 0 := by linarith [houtU i hi]
                rcases mul_eq_zero.1 h2 with h | h
                · linarith
                · linarith
              have hin0 : inflow G x 0 = b ^ (2*k) := by
                have := hbal 0; simp at this
                have h2 : b * (inflow G x 0 - b ^ (2*k)) = 0 := by
                  rw [hout0, hbn, pow_succ] at this; linear_combination -this
                rcases mul_eq_zero.1 h2 with h | h
                · linarith
                · linarith
              have hins : b * inflow G x q.s = b ^ (2*k) + y q.s := by
                have := hbal q.s; simp [q.s_ne_root] at this; linarith
              have hgeom : (1 - b) * ∑ i ∈ Finset.range (2*k), b^(i+1) = b - b^(2*k+1) := by
                have := geom_sum_mul b (2*k)
                rw [Finset.sum_congr rfl (fun i _ => pow_succ b i), ← Finset.sum_mul, pow_succ]
                linear_combination (-b) * this
              have hΔ := hΔgen b hb0 hb1 hbδ
              set S := ∑ i ∈ Finset.range (2*k), b^(i+1) with hS
              have hY2 : 2 * k * b ^ (2*k) + q.U.card * (b - b ^ (2*k)) + y q.s = S := by
                have h : (1 - b) * (2 * k * b ^ (2*k) + q.U.card * (b - b ^ (2*k)) + y q.s - S) = 0 := by
                  linear_combination hY - hgeom
                rcases mul_eq_zero.1 h with h | h
                · linarith
                · linarith
              have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk2
              have hab : b * (1 - b) ≤ b - b ^ (2*k) := by
                have : b ^ (2*k) ≤ b ^ 2 := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
                nlinarith
              have hbb : 0 < b * (1 - b) := mul_pos hb0 (by linarith)
              have hYeq : y q.s = ((k:ℝ) - q.U.card) * (b - b ^ (2*k)) -
                  ((k:ℝ) * b + k * b ^ (2*k) - S) := by linear_combination hY2
              have hU : q.U.card = k - 1 := by
                have hUk : q.U.card ≤ 2 * k := by omega
                by_contra hne
                rcases (by omega : q.U.card ≤ k - 2 ∨ k ≤ q.U.card) with h | h
                · have h' : (q.U.card : ℝ) ≤ k - 2 := by
                    have : ((q.U.card : ℕ) : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast h
                    rw [Nat.cast_sub hk2] at this; simpa using this
                  have : 2 * (b - b ^ (2*k)) ≤ ((k:ℝ) - q.U.card) * (b - b ^ (2*k)) :=
                    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                  linarith [hYbd.2, hΔ.2]
                · have h' : (k : ℝ) ≤ q.U.card := by exact_mod_cast h
                  have : ((k:ℝ) - q.U.card) * (b - b ^ (2*k)) ≤ 0 :=
                    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
                  linarith [hYbd.1, hΔ.1]
              have hL : q.L.card = k := by omega
              have hUR : (q.U.card : ℝ) = k - 1 := by rw [hU, Nat.cast_sub (by omega : 1 ≤ k)]; simp
              rw [hUR] at hYeq
              obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (k:ℝ) * b + k * b ^ (2*k) - S := ⟨_, rfl⟩
              rw [← hD] at hYeq hΔ
              have hYv : y q.s = (b - b ^ (2*k)) - D := by linear_combination hYeq
              have hxs : x (q.s, q.pi q.s) = b ^ (2*k) + y q.s := by rw [← F1]; exact houts
              have hapos : 0 < b ^ (2*k) := by positivity
              refine ⟨⟨hU, hL⟩, ?_, ?_⟩
              · have hps : q.pi q.s ≠ q.s := q.fixedPointFree q.s
                rcases hcase _ hps with h | h | h
                · exfalso
                  have h0' : inflow G x (q.pi q.s) = b ^ (2*k) := by rw [h]; exact hin0
                  rw [hxs, h0'] at F3
                  linarith [hYbd.1]
                · exfalso
                  have hinl := hinL _ h
                  rw [hxs] at F3
                  have h1 := mul_le_mul_of_nonneg_left F3 hb0.le
                  have h2 : b ^ (2*k) ≤ b ^ 3 := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
                  rw [hinl, hYv] at h1
                  have h3 : b * (b * (1 - b) - D) ≤ 0 := by
                    have e : b * (b * (1 - b) - D) = b * (b ^ (2*k) + (b - b ^ (2*k) - D)) - b ^ 3 := by ring
                    rw [e]; linarith
                  have h4 : 0 < b * (b * (1 - b) - D) := mul_pos hb0 (by linarith [hΔ.2])
                  linarith
                · exact h
              · have hs1 : q.s - 1 ≠ q.s := by
                  intro h; have := q.fixedPointFree (q.s - 1); rw [h] at this; exact this (by rw [← h, hpis1, h])
                rcases hcase _ hs1 with h | h | h
                · simp [R, h]
                · exfalso
                  rw [houtL _ h, ← F2] at F4
                  have h1 := mul_le_mul_of_nonneg_left F4 hb0.le
                  rw [hins] at h1
                  have h2 : b * b ^ (2*k) < b ^ (2*k) := mul_lt_of_lt_one_left hapos hb1
                  linarith [hYbd.1]
                · exfalso
                  rw [houtU _ h, ← F2] at F4
                  have h1 := mul_le_mul_of_nonneg_left F4 hb0.le
                  rw [hins, hYv] at h1
                  have : b * (1 - b) ≤ D := by linarith
                  linarith [hΔ.2]
            have hdisjA : Disjoint (Finset.univ.image (fun i : Fin n => (i, q.pi i)))
                ((Finset.univ.erase q.s).image (fun i => (i, q.pi (i - 1)))) := by
              rw [Finset.disjoint_left]
              intro e he he'
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase] at he he'
              obtain ⟨i, rfl⟩ := he
              obtain ⟨j, -, hj⟩ := he'
              simp only [Prod.mk.injEq] at hj
              obtain ⟨rfl, h2⟩ := hj
              have h := q.pi.injective h2
              apply hone
              have h3 : j - 1 + 1 = j := sub_add_cancel j 1
              rw [h] at h3
              exact add_eq_left.1 h3
            have hsums : ∀ (G : Digraph n) (x : Fin n × Fin n → ℝ),
                q.arcs ⊆ G.E → (∀ e ∉ q.arcs, x e = 0) →
                (∀ i, outflow G x i = x (i, q.pi i) + if i = q.s then 0 else x (i, q.pi (i-1))) ∧
                (∀ i, inflow G x (q.pi i) = x (i, q.pi i) + if i+1 = q.s then 0 else x (i+1, q.pi i)) := by
              intro G x hsub hx
              have hsum : ∀ f : Fin n × Fin n → ℝ,
                  (∀ e ∉ q.arcs, f e = 0) →
                  ∑ e ∈ G.E, f e = (∑ i : Fin n, f (i, q.pi i)) +
                    ∑ i ∈ Finset.univ.erase q.s, f (i, q.pi (i-1)) := by
                intro f hf
                rw [← Finset.sum_subset hsub (fun e _ he => hf e he)]
                unfold Quadruple.arcs
                rw [Finset.sum_union hdisjA, Finset.sum_image, Finset.sum_image]
                · intro i hi j hj h; exact congrArg Prod.fst h
                · intro i hi j hj h; exact congrArg Prod.fst h
              constructor
              · intro i
                unfold outflow
                rw [Finset.sum_filter, hsum (fun e => if e.1 = i then x e else 0)]
                · simp
                · intro e he; simp [hx e he]
              · intro i
                unfold inflow
                rw [Finset.sum_filter, hsum (fun e => if e.2 = q.pi i then x e else 0)]
                · simp only [Equiv.apply_eq_iff_eq]
                  have heq : ∀ j : Fin n, j - 1 = i ↔ j = i + 1 := by
                    intro j; exact sub_eq_iff_eq_add
                  simp only [heq]
                  simp
                · intro e he; simp [hx e he]
            clear hcardA hcardpart
            set_option maxHeartbeats 4000000 in
            have hchar : ∀ (hU : q.U.card = k-1) (hL : q.L.card = k)
                (hpi : q.pi q.s ∈ q.U) (hs : q.s - 1 ∈ R n),
                q.Feasible ↔ IsIStar q (-1) := by
              set_option maxHeartbeats 4000000 in
              · intro hU hL hpi hs
                have hs0 : q.s - 1 = 0 := by simpa [R] using hs
                have hs1 : q.s = 1 := sub_eq_zero.mp hs0
                have hn5 : 5 ≤ n := by omega
                have hv1 : (1 : Fin n).val = 1 := by
                  change 1 % n = 1
                  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : (1:ℕ) < 5) hn5)
                have hv2 : (2 : Fin n).val = 2 := by
                  change 2 % n = 2
                  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : (2:ℕ) < 5) hn5)
                have hvm : (-1 : Fin n).val = n-1 := by
                  rw [Fin.val_neg', hv1]
                  exact Nat.mod_eq_of_lt (Nat.sub_lt (lt_of_lt_of_le (by decide : (0:ℕ) < 5) hn5) (by decide : 0 < 1))
                have hp0 : q.pi 0 = 1 := by
                  have := (q.successor_iff 0).2 hs0.symm
                  simpa only [zero_add] using this
                have hps : ∀ i : Fin n, q.pi i = q.s ↔ i = 0 := by
                  intro i
                  rw [hs1, ← hp0, q.pi.apply_eq_iff_eq]
                have hact : ∀ i : Fin n, i ∈ active q ↔ 2 ≤ i.val := by
                  intro i
                  simp only [active, hs1, hs0, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                    Finset.mem_singleton, true_and, not_or, sub_self]
                  simp only [Fin.ext_iff, hv1, Fin.val_zero]
                  omega
                have hclasses : ∀ i : Fin n, i ∈ q.L ∨ i ∈ q.U ↔ 2 ≤ i.val := by
                  intro i
                  rw [← Finset.mem_union, q.partition]
                  simp only [hs1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                    Finset.mem_singleton, true_and, not_or, Fin.ext_iff, hv1, Fin.val_zero]
                  omega
                have hLnotU : ∀ i ∈ q.L, i ∉ q.U := fun i hi => Finset.disjoint_left.1 q.disjoint hi
                have hrank : ∀ i ∈ active q, rank q i = i.val - 2 := by
                  intro i hi
                  have hi' := (hact i).1 hi
                  unfold rank
                  rw [hs1, show (1 : Fin n)+1 = 2 by apply Fin.ext; rw [Fin.val_add, hv1, hv2]; exact Nat.mod_eq_of_lt (by omega),
                    Fin.sub_val_of_le (show (2 : Fin n) ≤ i by change (2 : Fin n).val ≤ i.val; omega), hv2]
                have hI : ∀ i j : Fin n, j ∈ I q i ↔ 2 ≤ i.val ∧ 2 ≤ j.val ∧ j.val ≤ i.val := by
                  intro i j
                  by_cases hi : i ∈ active q
                  · simp only [I, if_pos hi, Finset.mem_filter]
                    constructor
                    · rintro ⟨hj, hh⟩
                      rw [hrank j hj, hrank i hi] at hh
                      have hi2 := (hact i).1 hi
                      have hj2 := (hact j).1 hj
                      exact ⟨hi2, hj2, by omega⟩
                    · rintro ⟨hi', hj', hji⟩
                      have hj := (hact j).2 hj'
                      exact ⟨hj, by rw [hrank j hj, hrank i hi]; omega⟩
                  · simp only [I, if_neg hi, Finset.notMem_empty, false_iff]
                    have := (hact i).not.mp hi
                    omega
                have hIfinal : I q (-1) = active q := by
                  ext j
                  rw [hI, hact, hvm]
                  have := j.isLt
                  omega
                have hprev : ∀ j : Fin n, j ∈ I q ((-1)-1) ↔ 2 ≤ j.val ∧ j.val ≤ n-2 := by
                  intro j
                  have hm0 : (-1 : Fin n) ≠ 0 := by simp only [ne_eq, Fin.ext_iff, hvm, Fin.val_zero]; omega
                  rw [hI, Fin.val_sub_one_of_ne_zero hm0, hvm]
                  omega
                have hLU : ∀ i ∈ q.L ∪ q.U, i ≠ 0 ∧ i ≠ q.s := by
                  intro i hi
                  rw [q.partition] at hi
                  simpa using hi
                have hsumclass : ∀ f : Fin n → ℝ,
                    ∑ i, f i = f 0 + f q.s + ∑ i ∈ q.L, f i + ∑ i ∈ q.U, f i := by
                  intro f
                  have hp : Finset.univ = ({0, q.s} ∪ (q.L ∪ q.U)) := by
                    rw [q.partition]
                    ext i; simp <;> tauto
                  have hd : Disjoint ({0, q.s} : Finset (Fin n)) (q.L ∪ q.U) := by
                    rw [q.partition]; simp
                  rw [hp, Finset.sum_union hd, Finset.sum_union q.disjoint]
                  simp [q.s_ne_root, Ne.symm q.s_ne_root]
                  ring
                let T : ℝ → ℕ → ℝ := fun b m => ∑ j ∈ Finset.range m, b^j
                have hT : ∀ b m, (1-b) * T b m = 1-b^m := by
                  intro b m
                  have := geom_sum_mul b m
                  dsimp [T]; linear_combination -this
                have hTc : ∀ m, Continuous (fun b => T b m) := by
                  intro m; dsimp [T]; fun_prop
                have hT1 : ∀ m, T 1 m = m := by intro m; simp [T]
                let E : ℝ → ℝ := fun b => ∑ i ∈ Finset.range k, (1-b^i)*(1-b^(2*k-1-i))
                let F : ℝ → ℝ := fun b => ∑ i ∈ Finset.range k, T b i * T b (2*k-1-i)
                have hEfac : ∀ b, E b = (1-b)^2 * F b := by
                  intro b
                  dsimp [E, F]
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [← hT b i, ← hT b (2*k-1-i)]
                  ring
                have hEc : Continuous E := by dsimp [E]; fun_prop
                have hFc : Continuous F := by
                  dsimp [F]; exact continuous_finset_sum _ (fun i _ => (hTc i).mul (hTc _))
                have hE1 : E 1 = 0 := by simp [E]
                have hEpoly : ∀ b, E b = k + k*b^(n-2) - T b (n-1) := by
                  intro b
                  have hn2 : n-2 = 2*k-1 := by omega
                  have hn1 : n-1 = 2*k := by omega
                  rw [hn2, hn1]
                  have hp : T b (2*k) = ∑ i ∈ Finset.range k, (b^i + b^(2*k-1-i)) := by
                    dsimp [T]
                    rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
                    congr 1
                    rw [← Finset.sum_range_reflect]
                    apply Finset.sum_congr rfl
                    intro i hi
                    have := Finset.mem_range.1 hi
                    congr 1; omega
                  rw [hp]
                  have ht : ∀ i ∈ Finset.range k,
                      (1-b^i)*(1-b^(2*k-1-i)) = (1+b^(2*k-1)) - (b^i+b^(2*k-1-i)) := by
                    intro i hi
                    have := Finset.mem_range.1 hi
                    have he : b^i*b^(2*k-1-i) = b^(2*k-1) := by
                      rw [← pow_add]; congr 1; omega
                    linear_combination he
                  dsimp [E]
                  rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib]
                  simp <;> ring
                have hEb : ∀ᶠ b : ℝ in nhdsWithin 1 (Set.Iio 1),
                    0 < b ∧ b < 1 ∧ 0 ≤ E b ∧ E b < 1-b := by
                  have hpos : ∀ᶠ b : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < b :=
                    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))
                  have hlt : ∀ᶠ b : ℝ in nhdsWithin 1 (Set.Iio 1), b < 1 := self_mem_nhdsWithin
                  have hsmall : ∀ᶠ b : ℝ in nhdsWithin 1 (Set.Iio 1), (1-b)*F b < 1 := by
                    apply eventually_nhdsWithin_of_eventually_nhds
                    have hc : Continuous (fun b : ℝ => (1-b)*F b) := (continuous_const.sub continuous_id).mul hFc
                    exact hc.continuousAt.eventually (Iio_mem_nhds (by simp))
                  filter_upwards [hpos, hlt, hsmall] with b hb hb1 hf
                  refine ⟨hb, hb1, ?_, ?_⟩
                  · dsimp [E]
                    apply Finset.sum_nonneg
                    intro i hi
                    exact mul_nonneg (by linarith [pow_le_one₀ hb.le hb1.le (n := i)])
                      (by linarith [pow_le_one₀ hb.le hb1.le (n := 2*k-1-i)])
                  · rw [hEfac]; nlinarith
                let O : ℝ → Fin n → ℝ := fun b i =>
                  if i = 0 then 1 else if i = q.s then b-b*E b else if i ∈ q.U then b else b^(n-1)
                let J : ℝ → Fin n → ℝ := fun b i =>
                  if i = 0 then b^(n-1) else if i = q.s then 1-E b else if i ∈ q.U then 1 else b^(n-2)
                have hOval : ∀ b,
                    O b 0 = 1 ∧ O b q.s = b-b*E b ∧
                    (∀ i ∈ q.L, O b i = b^(n-1)) ∧ (∀ i ∈ q.U, O b i = b) := by
                  intro b
                  refine ⟨by simp [O], by simp [O, q.s_ne_root], ?_, ?_⟩
                  · intro i hi
                    obtain ⟨hi0, his⟩ := hLU i (Finset.mem_union_left _ hi)
                    simp [O, hi0, his, hLnotU i hi]
                  · intro i hi
                    obtain ⟨hi0, his⟩ := hLU i (Finset.mem_union_right _ hi)
                    simp [O, hi0, his, hi]
                have hJval : ∀ b,
                    J b 0 = b^(n-1) ∧ J b q.s = 1-E b ∧
                    (∀ i ∈ q.L, J b i = b^(n-2)) ∧ (∀ i ∈ q.U, J b i = 1) := by
                  intro b
                  refine ⟨by simp [J], by simp [J, q.s_ne_root], ?_, ?_⟩
                  · intro i hi
                    obtain ⟨hi0, his⟩ := hLU i (Finset.mem_union_left _ hi)
                    simp [J, hi0, his, hLnotU i hi]
                  · intro i hi
                    obtain ⟨hi0, his⟩ := hLU i (Finset.mem_union_right _ hi)
                    simp [J, hi0, his, hi]
                let D : ℝ → Fin n → ℝ := fun b i => J b (q.pi i) - O b i
                have hDzero : ∀ b, D b 0 = -E b := by
                  intro b
                  dsimp [D]
                  rw [hp0, ← hs1, (hJval b).2.1, (hOval b).1]; ring
                have hDs : ∀ b, D b q.s = (1-b)+b*E b := by
                  intro b
                  dsimp [D]
                  rw [(hJval b).2.2.2 _ hpi, (hOval b).2.1]; ring
                have hDsum : ∀ b, ∑ i, D b i = 0 := by
                  intro b
                  dsimp [D]
                  rw [Finset.sum_sub_distrib, Equiv.sum_comp q.pi, hsumclass (J b), hsumclass (O b)]
                  obtain ⟨ho0, hos, hoL, hoU⟩ := hOval b
                  obtain ⟨hj0, hjs, hjL, hjU⟩ := hJval b
                  rw [ho0, hos, hj0, hjs, Finset.sum_congr rfl hoL, Finset.sum_congr rfl hoU,
                    Finset.sum_congr rfl hjL, Finset.sum_congr rfl hjU]
                  simp only [Finset.sum_const, nsmul_eq_mul, hL, hU, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
                  have ht := hT b (n-1)
                  have he := hEpoly b
                  have hp : b*b^(n-2) = b^(n-1) := by
                    rw [← pow_succ']; congr 1; omega
                  linear_combination -(1-b)*he + ht + (k:ℝ)*hp
                let Z : ℝ → Fin n → ℝ := fun b i =>
                  (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), D b j) - D b 0
                have hZ0 : ∀ b, Z b 0 = E b := by intro b; simp [Z, hDzero]
                have hZs : ∀ b, Z b q.s = 0 := by
                  intro b
                  have hf : (Finset.univ.filter (fun j : Fin n => j.val < q.s.val)) = {0} := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hs1, hv1,
                      Fin.ext_iff, Fin.val_zero]
                    omega
                  dsimp [Z]; rw [hf]; simp
                have hZrec : ∀ b i, Z b (i+1) = Z b i + D b i := by
                  intro b i
                  by_cases hi : i.val + 1 < n
                  · have hiv : (i+1).val = i.val+1 := by
                      rw [Fin.val_add, hv1, Nat.mod_eq_of_lt hi]
                    have hf : Finset.univ.filter (fun j : Fin n => j.val < (i+1).val) =
                        insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
                      ext j
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, hiv]
                      omega
                    dsimp [Z]
                    rw [hf, Finset.sum_insert (by simp)]
                    ring
                  · have hiv : i.val = n-1 := by have := i.isLt; omega
                    have hi0 : i+1 = (0 : Fin n) := by
                      apply Fin.ext
                      rw [Fin.val_add, hv1, hiv, Fin.val_zero]
                      have : n-1+1 = n := by omega
                      simp [this]
                    have hf : Finset.univ.filter (fun j : Fin n => j.val < i.val) = Finset.univ.erase i := by
                      ext j
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
                      constructor
                      · intro hj hji
                        subst j
                        exact (lt_irrefl _ hj)
                      · intro hne
                        have hval : j.val ≠ i.val := fun h => hne (Fin.ext h)
                        have hle : j.val ≤ i.val := by rw [hiv]; exact Nat.le_pred_of_lt j.isLt
                        exact lt_of_le_of_ne hle hval
                    dsimp [Z]
                    rw [hi0, hf]
                    simp only [Fin.val_zero, not_lt_zero', Finset.filter_false, Finset.sum_empty, zero_sub]
                    have hsum := Finset.sum_erase_add (s := Finset.univ) (f := D b) (Finset.mem_univ i)
                    rw [hDsum] at hsum
                    linarith
                let H : ℝ → Fin n → ℝ := fun b i =>
                  (if q.pi i ∈ q.U then T b (n-1) else if q.pi i = 0 then 0 else b^(n-2)) -
                  (if i ∈ q.U then T b (n-1)-1 else 0)
                have hHc : ∀ i, Continuous (fun b => H b i) := by
                  intro i
                  dsimp [H]
                  split_ifs <;> fun_prop (disch := intros; assumption)
                have hDH : ∀ b i, i ∈ active q → D b i = (1-b)*H b i := by
                  intro b i hi
                  have hi2 := (hact i).1 hi
                  have his : i ≠ q.s := by simp only [hs1, ne_eq, Fin.ext_iff, hv1]; omega
                  have hi0 : i ≠ 0 := by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega
                  have hpis : q.pi i ≠ q.s := fun h => hi0 ((hps i).1 h)
                  have ht := hT b (n-1)
                  have hp : b*b^(n-2) = b^(n-1) := by rw [← pow_succ']; congr 1; omega
                  dsimp [D, J, O, H]
                  simp only [hi0, his, hpis, if_false]
                  by_cases hp0 : q.pi i = 0
                  · have hpu : q.pi i ∉ q.U := by
                      intro h; have := hLU _ (Finset.mem_union_right _ h); exact this.1 hp0
                    have h0u : (0 : Fin n) ∉ q.U := by simpa only [hp0] using hpu
                    simp only [hp0, h0u, if_true, if_false]
                    split_ifs <;> nlinarith
                  · simp only [hp0, if_false]
                    split_ifs <;> nlinarith
                have hZprefix : ∀ b i, i ∈ active q →
                    Z b i = (1-b)*(1 + ∑ j ∈ (Finset.univ.filter (fun j : Fin n => 2 ≤ j.val ∧ j.val < i.val)), H b j) + b*E b := by
                  intro b i hi
                  have hi2 := (hact i).1 hi
                  have hp : Finset.univ.filter (fun j : Fin n => j.val < i.val) =
                      {0,q.s} ∪ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val ∧ j.val < i.val) := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
                      Finset.mem_singleton, Fin.ext_iff, hs1, hv1, Fin.val_zero]
                    omega
                  have hd : Disjoint ({0,q.s} : Finset (Fin n))
                      (Finset.univ.filter (fun j : Fin n => 2 ≤ j.val ∧ j.val < i.val)) := by
                    rw [Finset.disjoint_left]
                    intro j hj hj'
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                    have := (Finset.mem_filter.1 hj').2.1
                    rcases hj with rfl | rfl <;> simp only [hs1, hv1, Fin.val_zero] at this <;> omega
                  dsimp [Z]
                  rw [hp, Finset.sum_union hd]
                  simp only [Finset.sum_pair q.s_ne_root.symm, hDzero, hDs]
                  have hh : ∀ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val ∧ j.val < i.val),
                      D b j = (1-b)*H b j := by
                    intro j hj
                    exact hDH b j ((hact j).2 (Finset.mem_filter.1 hj).2.1)
                  rw [Finset.sum_congr rfl hh, ← Finset.mul_sum]
                  ring
                have hsnot : q.s ∉ q.U := by
                  intro h; exact (hLU _ (Finset.mem_union_right _ h)).2 rfl
                have h0not : (0 : Fin n) ∉ q.U := by
                  intro h; exact (hLU _ (Finset.mem_union_right _ h)).1 rfl
                have h0notL : (0 : Fin n) ∉ q.L := by
                  intro h; exact (hLU _ (Finset.mem_union_left _ h)).1 rfl
                have hcase : ∀ i : Fin n, i ≠ 0 → i ≠ q.s → i ∈ q.L ∨ i ∈ q.U := by
                  intro i hi0 his
                  have : i ∈ q.L ∪ q.U := by rw [q.partition]; simp [hi0, his]
                  simpa using this
                have hpoint : ∀ i ∈ active q,
                    ((if q.pi i ∈ q.U then 1 else 0) - (if i ∈ q.U then 1 else 0) : ℤ) =
                    (if i ∈ W q q.L q.U then 1 else 0) - (if i ∈ W q q.U q.L then 1 else 0) -
                      (if i ∈ W q q.U (R n) then 1 else 0) - (if i ∈ W q (R n) q.L then 1 else 0) := by
                  intro i hi
                  have hi2 := (hact i).1 hi
                  have hi0 : i ≠ 0 := by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega
                  have his : i ≠ q.s := by simp only [hs1, ne_eq, Fin.ext_iff, hv1]; omega
                  have hpis : q.pi i ≠ q.s := fun h => hi0 ((hps i).1 h)
                  rcases hcase i hi0 his with hil | hiu
                  · have hinu := hLnotU i hil
                    by_cases hp : q.pi i = 0
                    · simp [W, hi, hil, hinu, R, hp, h0not, h0notL, hi0]
                    · rcases hcase (q.pi i) hp hpis with hpl | hpu
                      · simp [W, hi, hil, hinu, hpl, hLnotU _ hpl, R, hp, hi0]
                      · have hpnl : q.pi i ∉ q.L := fun h => hLnotU _ h hpu
                        simp [W, hi, hil, hinu, hpu, hpnl, R, hp, hi0]
                  · have hinl : i ∉ q.L := fun h => hLnotU i h hiu
                    by_cases hp : q.pi i = 0
                    · simp [W, hi, hiu, hinl, R, hp, h0not, h0notL, hi0]
                    · rcases hcase (q.pi i) hp hpis with hpl | hpu
                      · simp [W, hi, hiu, hinl, hpl, hLnotU _ hpl, R, hp, hi0]
                      · have hpnl : q.pi i ∉ q.L := fun h => hLnotU _ h hpu
                        simp [W, hi, hiu, hinl, hpu, hpnl, R, hp, hi0]
                have hN : ∀ (P Q : Finset (Fin n)) i,
                    (∑ j ∈ I q i, if j ∈ W q P Q then (1:ℤ) else 0) = N q P Q i := by
                  intro P Q i
                  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, N]
                have hcutcount : ∀ i,
                    (∑ j ∈ I q i, ((if q.pi j ∈ q.U then 1 else 0) - (if j ∈ q.U then 1 else 0) : ℤ)) =
                      (N q q.L q.U i : ℤ) - downCount q i := by
                  intro i
                  have hh : ∀ j ∈ I q i,
                      ((if q.pi j ∈ q.U then 1 else 0) - (if j ∈ q.U then 1 else 0) : ℤ) =
                      (if j ∈ W q q.L q.U then 1 else 0) - (if j ∈ W q q.U q.L then 1 else 0) -
                        (if j ∈ W q q.U (R n) then 1 else 0) - (if j ∈ W q (R n) q.L then 1 else 0) := by
                    intro j hj
                    apply hpoint j
                    exact (hact j).2 ((hI i j).1 hj).2.1
                  rw [Finset.sum_congr rfl hh]
                  simp only [Finset.sum_sub_distrib, hN, downCount, Nat.cast_add]
                  ring
                have hsumact : ∀ f : Fin n → ℤ,
                    ∑ i, f i = f 0 + f q.s + ∑ i ∈ active q, f i := by
                  intro f
                  have hp : Finset.univ = ({0,q.s} ∪ active q) := by
                    ext i; simp [active, hs0] <;> tauto
                  have hd : Disjoint ({0,q.s} : Finset (Fin n)) (active q) := by
                    simp [active, hs0, Finset.disjoint_left]
                  rw [hp, Finset.sum_union hd, Finset.sum_pair q.s_ne_root.symm]
                have hfinal : downCount q (-1) = N q q.L q.U (-1) + 1 := by
                  let f : Fin n → ℤ := fun i => if i ∈ q.U then 1 else 0
                  have ht : ∑ i, (f (q.pi i) - f i) = 0 := by
                    rw [Finset.sum_sub_distrib, Equiv.sum_comp q.pi]; ring
                  rw [hsumact] at ht
                  have h0 : f (q.pi 0) - f 0 = 0 := by simp [f, hp0, ← hs1, hsnot, h0not]
                  have hs : f (q.pi q.s) - f q.s = 1 := by simp [f, hpi, hsnot]
                  rw [h0, hs, ← hIfinal] at ht
                  change (0:ℤ) + 1 + (∑ i ∈ I q (-1), ((if q.pi i ∈ q.U then 1 else 0) - (if i ∈ q.U then 1 else 0))) = 0 at ht
                  rw [hcutcount] at ht
                  omega
                have hHv : ∀ i ∈ active q,
                    H 1 i = 1 + ((n-2:ℕ):ℝ)*
                      ((if q.pi i ∈ q.U then 1 else 0) - (if i ∈ q.U then 1 else 0)) -
                      (if q.pi i = 0 then 1 else 0) := by
                  intro i hi
                  have hnn : ((n-1:ℕ):ℝ) = ((n-2:ℕ):ℝ)+1 := by
                    exact_mod_cast (show n-1 = (n-2)+1 by omega)
                  have hp : q.pi i ∈ q.U → q.pi i ≠ 0 := by
                    intro h; exact (hLU _ (Finset.mem_union_right _ h)).1
                  dsimp [H]
                  rw [hT1, hnn]
                  by_cases hu : q.pi i ∈ q.U
                  · simp [hu, hp hu]; split_ifs <;> ring
                  · simp only [hu, if_false, one_pow]
                    split_ifs <;> ring
                have hHcount : ∀ i,
                    (∑ j ∈ I q i, H 1 j) = (I q i).card + ((n-2:ℕ):ℝ)*
                      ((N q q.L q.U i : ℝ) - downCount q i) -
                      ((I q i).filter (fun j => q.pi j = 0)).card := by
                  intro i
                  have hh : ∀ j ∈ I q i, H 1 j = 1 + ((n-2:ℕ):ℝ)*
                      ((if q.pi j ∈ q.U then 1 else 0) - (if j ∈ q.U then 1 else 0)) -
                        (if q.pi j = 0 then 1 else 0) := by
                    intro j hj
                    apply hHv j
                    exact (hact j).2 ((hI i j).1 hj).2.1
                  have hc : (∑ j ∈ I q i, ((if q.pi j ∈ q.U then 1 else 0) - (if j ∈ q.U then 1 else 0) : ℝ)) =
                      (N q q.L q.U i : ℝ) - downCount q i := by
                    have hh := hcutcount i
                    exact_mod_cast hh
                  rw [Finset.sum_congr rfl hh]
                  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole, hc]
                have hIcard : ∀ i, i ∈ active q → (I q i).card = i.val - 1 := by
                  intro i hi
                  have hi2 := (hact i).1 hi
                  have he : I q i = Finset.Icc (2 : Fin n) i := by
                    ext j
                    rw [hI]
                    simp only [Finset.mem_Icc, Fin.le_iff_val_le_val, hv2]
                    omega
                  rw [he, Fin.card_Icc, hv2]
                  omega
                have hroot : ∀ i, i.val = n-2 → 0 < ((I q i).filter (fun j => q.pi j = 0)).card := by
                  intro i hi
                  let r := q.pi.symm 0
                  have hrp : q.pi r = 0 := q.pi.apply_symm_apply 0
                  have hr0 : r ≠ 0 := by intro h; rw [h, hp0] at hrp; exact hone hrp
                  have hrs : r ≠ q.s := by
                    intro h
                    have h0 : q.pi q.s = 0 := by simpa [h] using hrp
                    exact h0not (h0 ▸ hpi)
                  have hrm : r ≠ -1 := by
                    intro h
                    have h0 : q.pi (-1) = (-1 : Fin n)+1 := by simpa [h] using hrp
                    have hh := (q.successor_iff (-1)).1 h0
                    rw [hs0, Fin.ext_iff, hvm, Fin.val_zero] at hh
                    omega
                  have hr2 : 2 ≤ r.val := (hclasses r).1 (hcase r hr0 hrs)
                  have hrle : r.val ≤ n-2 := by
                    have := r.isLt
                    have hh : r.val ≠ n-1 := by intro h; apply hrm; apply Fin.ext; rw [h, hvm]
                    omega
                  apply Finset.card_pos.2
                  exact ⟨r, Finset.mem_filter.2 ⟨(hI i r).2 ⟨by omega, hr2, by omega⟩, hrp⟩⟩
                let B : ℝ → Fin n → ℝ := fun b i => 1 +
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n => 2 ≤ j.val ∧ j.val < i.val), H b j + b*(1-b)*F b
                have hBc : ∀ i, Continuous (fun b => B b i) := by
                  intro i
                  dsimp [B]
                  exact (continuous_const.add (continuous_finset_sum _ (fun j _ => hHc j))).add
                    ((continuous_id.mul (continuous_const.sub continuous_id)).mul hFc)
                have hZB : ∀ b i, i ∈ active q → Z b i = (1-b)*B b i := by
                  intro b i hi
                  rw [hZprefix b i hi, hEfac]
                  dsimp [B]; ring
                have hP : ∀ i, i ∈ active q →
                    Finset.univ.filter (fun j : Fin n => 2 ≤ j.val ∧ j.val < i.val) = I q (i-1) := by
                  intro i hi
                  have hi2 := (hact i).1 hi
                  have hi0 : i ≠ 0 := by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega
                  ext j
                  rw [hI, Fin.val_sub_one_of_ne_zero hi0]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases hh : 2 ≤ i.val-1 <;> omega
                have hB1 : ∀ i, i ∈ active q → B 1 i = 1 + ∑ j ∈ I q (i-1), H 1 j := by
                  intro i hi
                  dsimp [B]
                  rw [hP i hi]
                  ring
                have hstarpos : IsIStar q (-1) → ∀ i ∈ active q, 0 < B 1 i := by
                  intro hstar i hi
                  have hi2 := (hact i).1 hi
                  rw [hB1 i hi]
                  by_cases hv : i.val = 2
                  · have he : I q (i-1) = ∅ := by
                      ext j
                      rw [hI, Fin.val_sub_one_of_ne_zero (show i ≠ 0 by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega)]
                      simp only [Finset.notMem_empty, iff_false, not_and]
                      omega
                    simp [he]
                  · have him : (i-1) ∈ I q ((-1)-1) := by
                      rw [hprev, Fin.val_sub_one_of_ne_zero (show i ≠ 0 by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega)]
                      have := i.isLt
                      omega
                    have hh := hstar.2.2 (i-1) him
                    rw [hHcount]
                    have hc : 0 ≤ (N q q.L q.U (i-1) : ℝ) - downCount q (i-1) := by
                      exact sub_nonneg.mpr (by exact_mod_cast hh)
                    have hr : (((I q (i-1)).filter (fun j => q.pi j = 0)).card : ℝ) ≤ (I q (i-1)).card := by
                      exact_mod_cast Finset.card_filter_le (I q (i-1)) (fun j => q.pi j = 0)
                    have hn : (0 : ℝ) ≤ ((n-2:ℕ):ℝ) := by positivity
                    have hm := mul_nonneg hn hc
                    linarith only [hr, hm]
                have hstarof : (∀ i ∈ active q, 0 ≤ B 1 i) → IsIStar q (-1) := by
                  intro hh
                  refine ⟨(hact _).2 (by rw [hvm]; omega), hfinal, ?_⟩
                  intro j hj
                  have hjv := (hprev j).1 hj
                  let i : Fin n := j+1
                  have hiv : i.val = j.val+1 := by
                    dsimp [i]
                    rw [Fin.val_add, hv1, Nat.mod_eq_of_lt (by omega)]
                  have hia : i ∈ active q := (hact i).2 (by omega)
                  have hb := hh i hia
                  rw [hB1 i hia, show i-1=j by dsimp [i]; simp, hHcount, hIcard j ((hact j).2 hjv.1)] at hb
                  by_contra hneg
                  have hdiff : ((N q q.L q.U j : ℝ) - downCount q j) ≤ -1 := by
                    have : N q q.L q.U j + 1 ≤ downCount q j := by omega
                    exact_mod_cast (show (N q q.L q.U j : ℤ) - downCount q j ≤ -1 by omega)
                  have hlen : ((j.val-1 : ℕ):ℝ) ≤ ((n-3:ℕ):ℝ) := by exact_mod_cast (show j.val-1 ≤ n-3 by omega)
                  have hn : (0:ℝ) ≤ ((n-2:ℕ):ℝ) := by positivity
                  have hmul := mul_le_mul_of_nonneg_left hdiff hn
                  have hcast : ((n-2:ℕ):ℝ) = ((n-3:ℕ):ℝ)+1 := by exact_mod_cast (show n-2=(n-3)+1 by omega)
                  have hr0 : (0:ℝ) ≤ (((I q j).filter (fun t => q.pi t=0)).card : ℝ) := by positivity
                  by_cases hjlast : j.val = n-2
                  · have hroot' : (0:ℝ) < (((I q j).filter (fun t => q.pi t=0)).card : ℝ) := by exact_mod_cast hroot j hjlast
                    linarith only [hb, hmul, hcast, hlen, hroot']
                  · have hlen' : ((j.val-1:ℕ):ℝ)+1 ≤ ((n-3:ℕ):ℝ) := by
                      exact_mod_cast (show j.val-1+1 ≤ n-3 by omega)
                    linarith only [hb, hmul, hcast, hlen', hr0]
                have hconst : ∀ f : Fin n → ℝ, (∀ i, f (i+1) = f i) → ∀ i, f i = f q.s := by
                  intro f hf
                  have hc : ∀ m (i : Fin n), i.val = m → f i = f 0 := by
                    intro m
                    induction m with
                    | zero =>
                      intro i hi
                      have : i=0 := Fin.ext hi
                      simp [this]
                    | succ m ih =>
                      intro i hi
                      let j : Fin n := ⟨m, by have := i.isLt; omega⟩
                      have hj : j+1=i := by
                        apply Fin.ext
                        rw [Fin.val_add, hv1, Nat.mod_eq_of_lt (by have := i.isLt; dsimp [j]; omega)]
                        exact hi.symm
                      rw [← hj, hf j]
                      exact ih j rfl
                  intro i
                  exact (hc i.val i rfl).trans (hc q.s.val q.s rfl).symm
                let G : Digraph n := ⟨q.arcs, hloop⟩
                have hInd : ∀ b : ℝ, 0 < b → b < 1 → IsIndependent b q.basis := by
                  intro b hb hb1
                  rw [IsIndependent, Fintype.linearIndependent_iff]
                  intro c hc
                  let v : ((Fin n × Fin n) ⊕ Fin n) → ℝ := fun z =>
                    if hz : z ∈ q.basis.vars then c ⟨z,hz⟩ else 0
                  let x : Fin n × Fin n → ℝ := fun e => v (Sum.inl e)
                  let a : ℝ := v (Sum.inr q.s)
                  have hx : ∀ e ∉ q.arcs, x e = 0 := by
                    intro e he
                    dsimp [x, v]
                    have hz : Sum.inl e ∉ q.basis.vars := by simpa [Basis.vars, Quadruple.basis] using he
                    exact dif_neg hz
                  have hr : ∀ row : Fin n ⊕ Fin n,
                      (∑ e ∈ q.arcs, x e * WHColumn b (Sum.inl e) row) +
                        a * WHColumn b (Sum.inr q.s) row = 0 := by
                    intro row
                    have hh := congrFun hc row
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
                    have ht : (∑ z : q.basis.vars, c z * WHColumn b z.val row) =
                        ∑ z ∈ q.basis.vars, v z * WHColumn b z row := by
                      rw [← Finset.sum_coe_sort q.basis.vars]
                      apply Finset.sum_congr rfl
                      intro z hz
                      simp [v]
                    rw [ht] at hh
                    change (∑ z ∈ q.arcs.image Sum.inl ∪ ({q.s} : Finset (Fin n)).image Sum.inr,
                      v z * WHColumn b z row) = 0 at hh
                    have hd : Disjoint (q.arcs.image (Sum.inl : Fin n × Fin n → (Fin n × Fin n) ⊕ Fin n))
                        (({q.s} : Finset (Fin n)).image Sum.inr) := by
                      rw [Finset.disjoint_left]
                      intro z hz hz'
                      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
                      simp at hz'
                    rw [Finset.sum_union hd, Finset.sum_image, Finset.sum_image] at hh
                    · simpa only [Finset.sum_singleton, x, a] using hh
                    · intro i hi j hj hh; exact Sum.inr_injective hh
                    · intro i hi j hj hh; exact Sum.inl_injective hh
                  have hbal : ∀ i, outflow G x i - b*inflow G x i = 0 := by
                    intro i
                    have hh := hr (Sum.inl i)
                    simp only [WHColumn, mul_zero, add_zero] at hh
                    have he : ∀ e : Fin n × Fin n,
                        x e * ((if e.1=i then 1 else 0) - b*(if e.2=i then 1 else 0)) =
                          (if e.1=i then x e else 0) - b*(if e.2=i then x e else 0) := by
                      intro e; split_ifs <;> ring
                    rw [Finset.sum_congr rfl (fun e _ => he e), Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
                    simpa only [outflow, inflow, Finset.sum_filter, G] using hh
                  have hout : ∀ i, outflow G x i = if i=q.s then a else 0 := by
                    intro i
                    have hh := hr (Sum.inr i)
                    simp only [WHColumn] at hh
                    have he : ∀ e : Fin n × Fin n,
                        x e * (if e.1=i then 1 else 0) = (if e.1=i then x e else 0) := by
                      intro e; split_ifs <;> ring
                    rw [Finset.sum_congr rfl (fun e _ => he e)] at hh
                    have heq : outflow G x i = ∑ e ∈ q.arcs, if e.1=i then x e else 0 := by
                      simp only [outflow, G, Finset.sum_filter]
                    rw [← heq] at hh
                    by_cases hi : i=q.s
                    · subst i; simp only [if_true, mul_neg, mul_one] at hh ⊢; linarith only [hh]
                    · simp [Ne.symm hi, hi] at hh ⊢; exact hh
                  have ha : a=0 := by
                    have hh : ∑ i, (outflow G x i - b*inflow G x i) = 0 := by simp [hbal]
                    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hflow G x] at hh
                    have ho : ∑ i, outflow G x i = a := by simp [hout]
                    rw [ho] at hh
                    have hm : (1-b)*a=0 := by linear_combination hh
                    exact (mul_eq_zero.mp hm).resolve_left (by linarith)
                  have ho : ∀ i, outflow G x i = 0 := by intro i; simp [hout, ha]
                  have hi : ∀ i, inflow G x i = 0 := by
                    intro i
                    have hh := hbal i
                    rw [ho] at hh
                    have hm : b*inflow G x i=0 := by linarith
                    exact (mul_eq_zero.mp hm).resolve_left hb.ne'
                  obtain ⟨hso, hsi⟩ := hsums G x (subset_refl _) hx
                  have ht : ∀ i, x (i,q.pi i) = 0 := by
                    have hc : ∀ i, x (i+1,q.pi (i+1)) = x (i,q.pi i) := by
                      intro i
                      have h1 := hsi i
                      have h2 := hso (i+1)
                      rw [hi] at h1
                      rw [ho, add_sub_cancel_right] at h2
                      linarith
                    have hs : x (q.s,q.pi q.s) = 0 := by
                      have hh := hso q.s
                      rw [ho] at hh
                      simpa using hh.symm
                    intro i
                    exact (hconst (fun i => x (i,q.pi i)) hc i).trans hs
                  have hall : ∀ e ∈ q.arcs, x e=0 := by
                    intro e he
                    simp only [Quadruple.arcs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, and_true,
                      Finset.mem_erase] at he
                    rcases he with ⟨i,rfl⟩ | ⟨i,his,rfl⟩
                    · exact ht i
                    · have hh := hso i
                      rw [ho, ht, if_neg his] at hh
                      linarith
                  intro z
                  rcases z with ⟨z,hz⟩
                  have hv : v z = c ⟨z,hz⟩ := by simp [v, hz]
                  rw [← hv]
                  cases z with
                  | inl e =>
                    exact hall e (by simpa [Basis.vars, Quadruple.basis] using hz)
                  | inr i =>
                    have his : i=q.s := by simpa [Basis.vars, Quadruple.basis] using hz
                    subst i
                    exact ha
                have hpow : ∀ b : ℝ, b*b^(n-2) = b^(n-1) := by
                  intro b; rw [← pow_succ']; congr 1; omega
                have hpown : ∀ b : ℝ, b*b^(n-1) = b^n := by
                  intro b; rw [← pow_succ']; congr 1; omega
                have hactual : ∀ (A : Digraph n) b x y,
                    q.arcs ⊆ A.E → 0 < b → b < 1 → IsBasicSolution A b q.basis x y →
                    (∀ i, outflow A x i = O b i) ∧ (∀ i, inflow A x i = J b i) ∧
                    (∀ i, (if i=q.s then 0 else x (i,q.pi (i-1))) = Z b i) := by
                  intro A b x y hsub hb hb1 hbasic
                  obtain ⟨hsh, hind, hcore, hx, hyL, hyU⟩ := hbasic
                  have hy := hys A b x y hcore hyL hyU
                  have hgeom : (1-b)*(1+b*T b (n-1)) = 1-b^n := by
                    have ht := hT b (n-1)
                    linear_combination b*ht - hpown b
                  have hc : 1 + (n-1:ℝ)*b^(n-1) + q.U.card*(b-b^(n-1)) + y q.s = 1+b*T b (n-1) := by
                    exact mul_left_cancel₀ (sub_ne_zero.mpr hb1.ne.symm) (hy.trans hgeom.symm)
                  have hnR : (n:ℝ)-1 = 2*k := by rw [hn]; push_cast; ring
                  have huR : (q.U.card:ℝ) = k-1 := by rw [hU, Nat.cast_sub (by omega : 1 ≤ k)]; simp
                  rw [hnR, huR] at hc
                  have hysv : y q.s = b-b^(n-1)-b*E b := by
                    linear_combination hc + b*(hEpoly b) + (k:ℝ)*(hpow b)
                  obtain ⟨hxG, hy0, hbal, hout⟩ := hcore
                  have ho : ∀ i, outflow A x i = O b i := by
                    intro i
                    have hh := hout i
                    by_cases hi0 : i=0
                    · subst i; simpa [O] using hh
                    · by_cases his : i=q.s
                      · subst i
                        rw [if_neg q.s_ne_root, if_neg q.s_ne_root, hysv] at hh
                        rw [(hOval b).2.1]; linarith
                      · rcases hcase i hi0 his with hil | hiu
                        · rw [if_neg hi0, if_neg hi0, hyL i hil] at hh
                          rw [(hOval b).2.2.1 i hil]; linarith
                        · rw [if_neg hi0, if_neg hi0, hyU i hiu] at hh
                          rw [(hOval b).2.2.2 i hiu]; linarith
                  have hj : ∀ i, inflow A x i = J b i := by
                    intro i
                    have hh := hbal i
                    rw [ho] at hh
                    have hmul : b*(inflow A x i - J b i)=0 := by
                      by_cases hi0 : i=0
                      · subst i
                        rw [(hOval b).1, if_pos rfl] at hh
                        rw [(hJval b).1]
                        linear_combination -hh - hpown b
                      · by_cases his : i=q.s
                        · subst i
                          rw [(hOval b).2.1, if_neg q.s_ne_root] at hh
                          rw [(hJval b).2.1]
                          linear_combination -hh
                        · rcases hcase i hi0 his with hil | hiu
                          · rw [(hOval b).2.2.1 i hil, if_neg hi0] at hh
                            rw [(hJval b).2.2.1 i hil]
                            linear_combination -hh - hpow b
                          · rw [(hOval b).2.2.2 i hiu, if_neg hi0] at hh
                            rw [(hJval b).2.2.2 i hiu]
                            linear_combination -hh
                    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb.ne')
                  obtain ⟨hso, hsi⟩ := hsums A x hsub hx
                  let z : Fin n → ℝ := fun i => if i=q.s then 0 else x (i,q.pi (i-1))
                  have hzrec : ∀ i, z (i+1) = z i + D b i := by
                    intro i
                    have h1 := hso i
                    have h2 := hsi i
                    rw [ho] at h1
                    rw [hj] at h2
                    change O b i = x (i,q.pi i) + z i at h1
                    have hh : (if i+1=q.s then 0 else x (i+1,q.pi i)) = z (i+1) := by simp [z]
                    rw [hh] at h2
                    dsimp [D]; linarith
                  have hz : ∀ i, z i = Z b i := by
                    have hh : ∀ i, (z (i+1)-Z b (i+1)) = z i-Z b i := by
                      intro i; rw [hzrec, hZrec]; ring
                    intro i
                    have hh' := hconst (fun i => z i-Z b i) hh i
                    have hzs : z q.s = 0 := by simp [z]
                    rw [hzs, hZs] at hh'
                    linarith
                  exact ⟨ho, hj, hz⟩
                have hpin : ∀ i : Fin n, q.pi (i-1) ≠ q.pi i := by
                  intro i hi
                  have hh := q.pi.injective hi
                  have hh' : i-1+1=i := sub_add_cancel i 1
                  rw [hh] at hh'
                  exact hone (add_eq_left.mp hh')
                let X : ℝ → Fin n × Fin n → ℝ := fun b e =>
                  if e.2=q.pi e.1 then O b e.1-Z b e.1
                  else if e.1≠q.s ∧ e.2=q.pi (e.1-1) then Z b e.1 else 0
                let Y : ℝ → Fin n → ℝ := fun b i =>
                  if i=0 then 0 else if i=q.s then b-b^(n-1)-b*E b else if i∈q.U then b-b^(n-1) else 0
                have hXt : ∀ b i, X b (i,q.pi i) = O b i-Z b i := by intro b i; simp [X]
                have hXz : ∀ b i, (if i=q.s then 0 else X b (i,q.pi (i-1))) = Z b i := by
                  intro b i
                  by_cases hi : i=q.s
                  · subst i; simp [hZs]
                  · simp [X, hi, hpin i]
                have hXA : ∀ b e, e ∉ q.arcs → X b e=0 := by
                  intro b e he
                  have hh : e.2 ≠ q.pi e.1 ∧ ¬(e.1≠q.s ∧ e.2=q.pi (e.1-1)) := by
                    constructor
                    · intro h
                      apply he
                      apply Finset.mem_union_left
                      exact Finset.mem_image.2 ⟨e.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩
                    · rintro ⟨his, hh⟩
                      apply he
                      apply Finset.mem_union_right
                      exact Finset.mem_image.2 ⟨e.1, Finset.mem_erase.2 ⟨his, Finset.mem_univ _⟩, Prod.ext rfl hh.symm⟩
                  simp [X, hh.1, hh.2]
                have hXYflows : ∀ b,
                    (∀ i, outflow G (X b) i = O b i) ∧ (∀ i, inflow G (X b) i = J b i) := by
                  intro b
                  obtain ⟨hso, hsi⟩ := hsums G (X b) (subset_refl _) (hXA b)
                  constructor
                  · intro i
                    rw [hso i, hXt, hXz]; ring
                  · intro i
                    obtain ⟨j,rfl⟩ := q.pi.surjective i
                    rw [hsi, hXt]
                    have hh : (if j+1=q.s then 0 else X b (j+1,q.pi j)) = Z b (j+1) := by
                      simpa only [add_sub_cancel_right] using hXz b (j+1)
                    rw [hh, hZrec]
                    dsimp [D]; ring
                have hXYcore : ∀ b, WHCore G b (X b) (Y b) := by
                  intro b
                  obtain ⟨ho, hj⟩ := hXYflows b
                  refine ⟨hXA b, by simp [Y], ?_, ?_⟩
                  · intro i
                    rw [ho, hj]
                    dsimp [O, J]
                    by_cases hi0 : i=0
                    · simp only [hi0, if_true]
                      linear_combination -hpown b
                    · simp only [hi0, if_false]
                      split_ifs <;> nlinarith only [hpow b]
                  · intro i
                    rw [ho]
                    dsimp [O, Y]
                    split_ifs <;> ring
                have hOc : ∀ i, Continuous (fun b => O b i) := by
                  intro i; dsimp [O]; split_ifs <;> fun_prop
                have hJc : ∀ i, Continuous (fun b => J b i) := by
                  intro i; dsimp [J]; split_ifs <;> fun_prop
                have hDc : ∀ i, Continuous (fun b => D b i) := by intro i; exact (hJc _).sub (hOc _)
                have hZc : ∀ i, Continuous (fun b => Z b i) := by
                  intro i; dsimp [Z]
                  exact (continuous_finset_sum _ (fun j _ => hDc j)).sub (hDc 0)
                have hO1 : ∀ i, O 1 i = 1 := by intro i; simp [O, hE1]
                have hJ1 : ∀ i, J 1 i = 1 := by intro i; simp [J, hE1]
                have hD1 : ∀ i, D 1 i = 0 := by intro i; simp [D, hO1, hJ1]
                have hZ1 : ∀ i, Z 1 i = 0 := by intro i; simp [Z, hD1]
                constructor
                · rintro ⟨A,hsub,hult⟩
                  apply hstarof
                  intro i hi
                  have hev : ∀ᶠ b : ℝ in nhdsWithin 1 (Set.Iio 1), 0 ≤ B b i := by
                    filter_upwards [hult] with b hbGam
                    obtain ⟨hb,hb1,x,y,hbasic,hwh⟩ := hbGam
                    have hz := (hactual A b x y hsub hb hb1 hbasic).2.2 i
                    have his : i≠q.s := by
                      have hi2 := (hact i).1 hi
                      simp only [hs1, ne_eq, Fin.ext_iff, hv1]; omega
                    have he : (i,q.pi (i-1)) ∈ A.E := by
                      apply hsub
                      apply Finset.mem_union_right
                      exact Finset.mem_image.2 ⟨i, Finset.mem_erase.2 ⟨his, Finset.mem_univ _⟩, rfl⟩
                    have hnn := hwh.2.1 _ he
                    rw [if_neg his, hZB b i hi] at hz
                    have heps : 0 < 1-b := by linarith
                    exact nonneg_of_mul_nonneg_right (hz ▸ hnn) heps
                  exact ge_of_tendsto ((hBc i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
                · intro hstar
                  refine ⟨G, subset_refl _, ?_⟩
                  have het : ∀ᶠ b : ℝ in nhdsWithin 1 (Set.Iio 1), ∀ i, 0 < O b i-Z b i := by
                    rw [Filter.eventually_all]
                    intro i
                    apply eventually_nhdsWithin_of_eventually_nhds
                    have hc := (hOc i).sub (hZc i)
                    exact Filter.Tendsto.eventually hc.continuousAt (Ioi_mem_nhds (by simp [hO1, hZ1]))
                  have hez : ∀ᶠ b : ℝ in nhdsWithin 1 (Set.Iio 1), ∀ i, 0 ≤ Z b i := by
                    rw [Filter.eventually_all]
                    intro i
                    by_cases hi0 : i=0
                    · subst i; filter_upwards [hEb] with b hb; simpa [hZ0] using hb.2.2.1
                    · by_cases his : i=q.s
                      · subst i; filter_upwards [] with b; simp [hZs]
                      · have hia : i ∈ active q := (hact i).2 ((hclasses i).1 (hcase i hi0 his))
                        have hbp : ∀ᶠ b : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < B b i := by
                          apply eventually_nhdsWithin_of_eventually_nhds
                          exact Filter.Tendsto.eventually (hBc i).continuousAt (Ioi_mem_nhds (hstarpos hstar i hia))
                        filter_upwards [hbp,hEb] with b hbp hb
                        rw [hZB b i hia]
                        exact (mul_pos (by linarith [hb.2.1]) hbp).le
                  filter_upwards [hEb,het,hez] with b hb ht hz
                  refine ⟨hb.1, hb.2.1, X b, Y b, ?_, ?_⟩
                  · refine ⟨hshape G (subset_refl _), hInd b hb.1 hb.2.1, hXYcore b, hXA b, ?_, ?_⟩
                    · intro i hi
                      change i ∈ q.L at hi
                      obtain ⟨hi0, his⟩ := hLU i (Finset.mem_union_left _ hi)
                      simp [Y, hi0, his, hLnotU i hi]
                    · intro i hi
                      change i ∈ q.U at hi
                      obtain ⟨hi0, his⟩ := hLU i (Finset.mem_union_right _ hi)
                      simp [Y, hi0, his, hi]
                  · refine ⟨hXYcore b, ?_, ?_⟩
                    · intro e he
                      change e ∈ q.arcs at he
                      simp only [Quadruple.arcs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, and_true,
                        Finset.mem_erase] at he
                      rcases he with ⟨i,rfl⟩ | ⟨i,his,rfl⟩
                      · rw [hXt]; exact (ht i).le
                      · have hh := hXz b i; rw [if_neg his] at hh; rw [hh]; exact hz i
                    · intro i hi0
                      have hba : 0 ≤ b-b^(n-1) := by
                        have hpowle : b^(n-1) ≤ b^1 := pow_le_pow_of_le_one hb.1.le hb.2.1.le (by omega)
                        simpa using sub_nonneg.mpr hpowle
                      by_cases his : i=q.s
                      · subst i
                        have hpowle : b^(n-1) ≤ b^2 := pow_le_pow_of_le_one hb.1.le hb.2.1.le (by omega)
                        have hbe : 0 ≤ b*E b := mul_nonneg hb.1.le hb.2.2.1
                        have hbe' : b*E b ≤ b*(1-b) := mul_le_mul_of_nonneg_left hb.2.2.2.le hb.1.le
                        simp only [Y, q.s_ne_root, if_false, if_true]
                        constructor <;> nlinarith only [hpowle, hbe, hbe']
                      · simp only [Y, hi0, his, if_false]
                        split_ifs <;> constructor <;> linarith only [hba]
            constructor
            · rintro ⟨G, hsub, hult⟩
              obtain ⟨h1, h2, h3⟩ := hmp3 G hsub hult
              exact ⟨h1, h2, h3, (hchar h1.1 h1.2 h2 h3).1 ⟨G, hsub, hult⟩⟩
            · rintro ⟨⟨hU, hL⟩, hpi, hs, hstar⟩
              exact (hchar hU hL hpi hs).2 hstar
        )
