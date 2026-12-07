-- Prove2me | solution 1 for XOSMax.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:52:39.244294+00:00
-- url     : https://prove2.me/submissions/deef2cb8-1801-4e68-a8db-d591c7df569e

import Mathlib
import Definitions.hex_4f.hex_e4.Def_XOSMax_IsKXOS
import Definitions.hex_f0.hex_4b.Def_XOSMax_IsMaximizerApprox
import Definitions.hex_6f.hex_2d.Def_XOSMax_Supplement_RandomizedProg

open XOSMax
open XOSMax.Supplement

open XOSMax OracleProg

/-- **Theorem 5 (zero-error reading supported by the proof).** Beating ratio `k-1` for `k`-XOS
maximization requires exponentially many value-oracle calls with high probability
(Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3, Theorem 5, pp.2 and 12).

**Formalization Note** The source's in-expectation definition of a randomized approximation
algorithm would make the displayed high-probability lower bound false: mixing exhaustive search
with a cheap failing run preserves an expected approximation while making few calls with constant
probability. The proof instead treats algorithms that find a sufficiently valuable set on every
run. Accordingly, `A` must return a `(k-1-ε)`-maximizer for every program in its support and every
instance in the hard distribution's support. Constants may depend on `k, ε`, never on `n`; dummy
elements cover all sufficiently large `n`. -/
theorem solution :
    ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ε < k - 1 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ D : PMF (Finset (Fin n) → ℝ),
          (∀ f ∈ D.support, IsKXOS k f) ∧
          ∀ A : RandomizedProg (Fin n) (Finset (Fin n)),
            (∀ f ∈ D.support, ∀ p ∈ A.support,
              IsMaximizerApprox Finset.univ (k - 1 - ε) f (run f p).1) →
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              1 - δ ≤ ∑' f, (D f).toReal *
                ∑' p, (A p).toReal *
                  if δ * Real.rpow 2 (C * Real.rpow n c) ≤ queries f p then 1 else 0 := by
                    have KEY : ∀ (K b v n : ℕ), 1 ≤ K → 2 ≤ b → 1 ≤ v → K * (b^3*v)^K * b ≤ n → ∀ α : ℝ, 0 < α →
                        α * (b:ℝ)^2 < K * ((b:ℝ)-1)^2 →
                        ∃ (Sig : Type) (_ : Fintype Sig) (_ : Nonempty Sig) (F : Sig → Finset (Fin n) → ℝ)
                          (g : Finset (Fin n) → ℝ), (∀ σ, IsKXOS (K+1) (F σ)) ∧
                          (∀ X, ((Finset.univ.filter (fun σ => F σ X ≠ g X)).card : ℝ) ≤
                              (((b:ℝ)-1)/b)^(b*v) * Fintype.card Sig) ∧
                          (∀ σ Y, IsMaximizerApprox Finset.univ α (F σ) Y → F σ Y ≠ g Y) := by
                      intro K b v n hK hb hv hn α hα hαb
                      classical
                      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = b^3 * v := ⟨_, rfl⟩
                      obtain ⟨M, hM⟩ : ∃ M : ℕ, M = m^K := ⟨_, rfl⟩
                      have hm1 : 1 ≤ m := by
                        rw [hm]; have : 1 ≤ b^3 := Nat.one_le_pow _ _ (by omega)
                        exact (Nat.mul_le_mul this hv : 1 * 1 ≤ b^3 * v)
                      have hcardΩ : Fintype.card (Fin K × Fin M × Fin b) ≤ n := by
                        simp only [Fintype.card_prod, Fintype.card_fin]; rw [hM, hm, ← Nat.mul_assoc]; exact hn
                      obtain ⟨e, he⟩ : ∃ e : (Fin K × Fin M × Fin b) → Fin n, Function.Injective e :=
                        ⟨_, ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcardΩ)).injective⟩
                      obtain ⟨W, W1, W2, W3, W4⟩ : ∃ W : Fin K → ℝ, (∀ s, 0 < W s) ∧ (∀ s, W s ≤ (m:ℝ)^K) ∧
                          (∀ s j, j < s → (m:ℝ) * W s ≤ W j) ∧ (∀ s, W s * (m:ℝ)^(s.val+1) = (m:ℝ)^K) := by
                        refine ⟨fun s => (m:ℝ)^(K-1-s.val), ?_, ?_, ?_, ?_⟩
                        · intro s; positivity
                        · intro s; apply pow_le_pow_right₀ (by exact_mod_cast hm1); omega
                        · intro s j hjs
                          have hjs' : j.val < s.val := hjs
                          simp only
                          rw [← pow_succ']
                          apply pow_le_pow_right₀ (by exact_mod_cast hm1); omega
                        · intro s; simp only; rw [← pow_add]; congr 1; have := s.isLt; omega
                      set H : ℝ := (Fintype.card (Fin K × Fin M × Fin b) : ℝ) * (b * (m:ℝ)^K) + 1 with hH
                      set P : Fin K → (Fin K × Fin M × Fin b) → ℝ := fun i x =>
                        if x.1 = i ∧ x.2.1.val < m^(x.1.val+1) then b * W x.1 else 0 with hP
                      set Hd : ((Fin K × Fin M) → Fin b) → (Fin K × Fin M × Fin b) → ℝ := fun σ x =>
                        if x.2.1.val < m^(x.1.val+1) then (if σ (x.1, x.2.1) ≠ x.2.2 then ((b:ℝ)-1) * W x.1 else -H)
                        else 0 with hHd
                      set pull : Finset (Fin n) → Finset (Fin K × Fin M × Fin b) := fun X =>
                        Finset.univ.filter (fun x => e x ∈ X) with hpull
                      have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
                      set g' : Finset (Fin K × Fin M × Fin b) → ℝ := fun Z =>
                        Finset.univ.sup' hne (fun i => ∑ x ∈ Z, P i x) with hg'
                      set hid : ((Fin K × Fin M) → Fin b) → Finset (Fin K × Fin M × Fin b) → ℝ := fun σ Z =>
                        ∑ x ∈ Z, Hd σ x with hhid
                      have lift : ∀ (φ : (Fin K × Fin M × Fin b) → ℝ) (X : Finset (Fin n)),
                          ∑ y ∈ X, (∑ x, if e x = y then φ x else 0) = ∑ x ∈ pull X, φ x := by
                        intro φ X
                        rw [Finset.sum_comm, hpull, Finset.sum_filter]
                        apply Finset.sum_congr rfl
                        intro x _
                        exact Finset.sum_ite_eq X (e x) (fun _ => φ x)
                      have Pnn : ∀ i x, 0 ≤ P i x := by
                        intro i x; simp only [hP]; split_ifs
                        · exact mul_nonneg (by positivity) (W1 _).le
                        · exact le_refl _
                      have g'nn : ∀ Z, 0 ≤ g' Z := by
                        intro Z
                        exact le_trans (Finset.sum_nonneg (fun x _ => Pnn ⟨0, hK⟩ x))
                          (Finset.le_sup' (fun i => ∑ x ∈ Z, P i x) (Finset.mem_univ ⟨0, hK⟩))
                      have DLa : ∀ σ Z, g' Z < hid σ Z → ∀ x ∈ Z, x.2.1.val < m^(x.1.val+1) →
                          σ (x.1, x.2.1) ≠ x.2.2 := by
                        intro σ Z hlt x0 hx0 hact
                        by_contra hc
                        have hHd0 : Hd σ x0 = -H := by simp only [hHd]; rw [if_pos hact, if_neg (by simpa using hc)]
                        have hbd : ∀ x, Hd σ x ≤ b * (m:ℝ)^K := by
                          intro x; simp only [hHd]
                          have hb0 : (0:ℝ) ≤ b := by positivity
                          have hmK : (0:ℝ) ≤ (m:ℝ)^K := by positivity
                          split_ifs
                          · have h1 := W2 x.1; have h2 := W1 x.1
                            have h3 : ((b:ℝ)-1) * W x.1 ≤ (b:ℝ) * W x.1 := by linarith
                            exact h3.trans (mul_le_mul_of_nonneg_left h1 hb0)
                          · have : 0 ≤ H := by rw [hH]; positivity
                            have := mul_nonneg hb0 hmK
                            linarith
                          · exact mul_nonneg hb0 hmK
                        have hsplit := Finset.add_sum_erase Z (Hd σ) hx0
                        have hrest : ∑ x ∈ Z.erase x0, Hd σ x ≤
                            (Fintype.card (Fin K × Fin M × Fin b) : ℝ) * (b * (m:ℝ)^K) := by
                          calc ∑ x ∈ Z.erase x0, Hd σ x ≤ ∑ x ∈ Z.erase x0, (b * (m:ℝ)^K) :=
                                Finset.sum_le_sum (fun x _ => hbd x)
                            _ = ((Z.erase x0).card : ℝ) * (b * (m:ℝ)^K) := by rw [Finset.sum_const, nsmul_eq_mul]
                            _ ≤ _ := by
                              apply mul_le_mul_of_nonneg_right _ (by positivity)
                              exact_mod_cast Finset.card_le_univ _
                        have := g'nn Z
                        have : hid σ Z = Hd σ x0 + ∑ x ∈ Z.erase x0, Hd σ x := by rw [hhid]; exact hsplit.symm
                        linarith
                      have DLb : ∀ σ Z, g' Z < hid σ Z →
                          b^2 * v < (Z.filter (fun x => x.2.1.val < m^(x.1.val+1))).card := by
                        intro σ Z hlt
                        have ha := DLa σ Z hlt
                        by_contra hle
                        push Not at hle
                        set Za := Z.filter (fun x => x.2.1.val < m^(x.1.val+1)) with hZa
                        have hhidZa : hid σ Z = ∑ x ∈ Za, ((b:ℝ)-1) * W x.1 := by
                          rw [hhid, hZa, Finset.sum_filter]
                          apply Finset.sum_congr rfl
                          intro x hx
                          simp only [hHd]
                          split_ifs with h1 h2
                          · rfl
                          · exact absurd (ha x hx h1) (by simpa using h2)
                          · rfl
                        have hZane : Za.Nonempty := by
                          by_contra hem
                          rw [Finset.not_nonempty_iff_eq_empty] at hem
                          rw [hhidZa, hem, Finset.sum_empty] at hlt
                          linarith [g'nn Z]
                        set j := (Za.image Prod.fst).min' (hZane.image _) with hj
                        have hjmem := Finset.min'_mem (Za.image Prod.fst) (hZane.image _)
                        rw [← hj, Finset.mem_image] at hjmem
                        obtain ⟨x0, hx0, hx0j⟩ := hjmem
                        have hjle : ∀ x ∈ Za, j ≤ x.1 := fun x hx =>
                          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
                        set Zj := Za.filter (fun x => x.1 = j) with hZj
                        set Zr := Za.filter (fun x => ¬ x.1 = j) with hZr
                        have hpub : ∑ x ∈ Z, P j x = (Zj.card : ℝ) * (b * W j) := by
                          rw [← nsmul_eq_mul, ← Finset.sum_const]
                          rw [hZj, hZa, Finset.filter_filter, Finset.sum_filter]
                          apply Finset.sum_congr rfl
                          intro x _
                          simp only [hP]
                          split_ifs with h1 h2 h2
                          · rw [h1.1]
                          · exact absurd ⟨h1.2, h1.1⟩ h2
                          · exact absurd ⟨h2.2, h2.1⟩ h1
                          · rfl
                        have hsplit : ∑ x ∈ Za, ((b:ℝ)-1) * W x.1 =
                            ∑ x ∈ Zj, ((b:ℝ)-1) * W x.1 + ∑ x ∈ Zr, ((b:ℝ)-1) * W x.1 :=
                          (Finset.sum_filter_add_sum_filter_not Za (fun x => x.1 = j) _).symm
                        have hj1 : ∑ x ∈ Zj, ((b:ℝ)-1) * W x.1 = (Zj.card : ℝ) * (((b:ℝ)-1) * W j) := by
                          rw [← nsmul_eq_mul, ← Finset.sum_const]
                          apply Finset.sum_congr rfl
                          intro x hx
                          rw [hZj, Finset.mem_filter] at hx
                          rw [hx.2]
                        have hb1 : (0:ℝ) ≤ (b:ℝ) - 1 := by
                          have : (2:ℝ) ≤ b := by exact_mod_cast hb
                          linarith
                        have hr : (m:ℝ) * ∑ x ∈ Zr, ((b:ℝ)-1) * W x.1 ≤ (Za.card : ℝ) * (((b:ℝ)-1) * W j) := by
                          rw [Finset.mul_sum]
                          calc ∑ x ∈ Zr, (m:ℝ) * (((b:ℝ)-1) * W x.1) ≤ ∑ x ∈ Zr, (((b:ℝ)-1) * W j) := by
                                apply Finset.sum_le_sum
                                intro x hx
                                rw [hZr, Finset.mem_filter] at hx
                                have hlt' : j < x.1 := lt_of_le_of_ne (hjle x hx.1) (Ne.symm hx.2)
                                have := W3 x.1 j hlt'
                                have e1 : (m:ℝ) * (((b:ℝ)-1) * W x.1) = ((b:ℝ)-1) * ((m:ℝ) * W x.1) := by ring
                                rw [e1]
                                exact mul_le_mul_of_nonneg_left this hb1
                            _ = (Zr.card : ℝ) * (((b:ℝ)-1) * W j) := by rw [Finset.sum_const, nsmul_eq_mul]
                            _ ≤ _ := by
                              apply mul_le_mul_of_nonneg_right _ (mul_nonneg hb1 (W1 j).le)
                              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
                        have hgj : ∑ x ∈ Z, P j x ≤ g' Z :=
                          Finset.le_sup' (fun i => ∑ x ∈ Z, P i x) (Finset.mem_univ j)
                        have hZj1 : (1:ℝ) ≤ Zj.card := by
                          have : 0 < Zj.card := Finset.card_pos.mpr ⟨x0, by rw [hZj, Finset.mem_filter]; exact ⟨hx0, hx0j⟩⟩
                          exact_mod_cast this
                        have hZac : (Za.card : ℝ) ≤ (b:ℝ)^2 * v := by exact_mod_cast hle
                        have hmr : (m:ℝ) = (b:ℝ)^3 * v := by rw [hm]; push_cast; ring
                        have hWj := W1 j
                        rw [hhidZa, hsplit, hj1] at hlt
                        rw [hpub] at hgj
                        have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
                        have key1 : (Zj.card : ℝ) * W j < ∑ x ∈ Zr, ((b:ℝ)-1) * W x.1 := by
                          have e1 : (Zj.card : ℝ) * (((b:ℝ)-1) * W j) = (Zj.card : ℝ) * ((b:ℝ) * W j) - (Zj.card : ℝ) * W j := by ring
                          linarith
                        have key2 : (m:ℝ) * ((Zj.card : ℝ) * W j) < (m:ℝ) * ∑ x ∈ Zr, ((b:ℝ)-1) * W x.1 :=
                          mul_lt_mul_of_pos_left key1 hmpos
                        have key3 : (Za.card : ℝ) * (((b:ℝ)-1) * W j) ≤ (b:ℝ)^2 * v * (((b:ℝ)-1) * W j) :=
                          mul_le_mul_of_nonneg_right hZac (mul_nonneg hb1 hWj.le)
                        have key4 : (m:ℝ) * W j ≤ (m:ℝ) * ((Zj.card : ℝ) * W j) :=
                          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hWj.le hZj1) hmpos.le
                        have hvpos : (0:ℝ) ≤ v := by positivity
                        have key5 : (b:ℝ)^2 * v * (((b:ℝ)-1) * W j) ≤ (m:ℝ) * W j := by
                          rw [hmr]
                          have e1 : (b:ℝ)^2 * v * (((b:ℝ)-1) * W j) = (b:ℝ)^3 * v * W j - (b:ℝ)^2 * v * W j := by ring
                          have e2 : 0 ≤ (b:ℝ)^2 * v * W j := mul_nonneg (mul_nonneg (sq_nonneg (b:ℝ)) hvpos) hWj.le
                          linarith
                        linarith
                      refine ⟨(Fin K × Fin M) → Fin b, inferInstance, ⟨fun _ => ⟨0, by omega⟩⟩,
                        fun σ X => max (g' (pull X)) (hid σ (pull X)), fun X => g' (pull X), ?_, ?_, ?_⟩
                      · -- XOS
                        intro σ
                        refine ⟨fun c y => ∑ x, if e x = y then
                          (Fin.lastCases (Hd σ x) (fun i => P i x) c : ℝ) else 0, ?_⟩
                        intro X
                        simp only [lift]
                        constructor
                        · rcases le_total (g' (pull X)) (hid σ (pull X)) with h | h
                          · refine ⟨Fin.last K, ?_⟩
                            simp only [Fin.lastCases_last]
                            rw [max_eq_right h]
                          · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => ∑ x ∈ pull X, P i x)
                            refine ⟨Fin.castSucc i, ?_⟩
                            simp only [Fin.lastCases_castSucc]
                            rw [max_eq_left h, hg']
                            exact hi.symm
                        · rintro _ ⟨c, rfl⟩
                          induction c using Fin.lastCases with
                          | last => simp only [Fin.lastCases_last]; exact le_max_right _ _
                          | cast i =>
                            simp only [Fin.lastCases_castSucc]
                            exact le_trans (Finset.le_sup' (fun i => ∑ x ∈ pull X, P i x) (Finset.mem_univ i))
                              (le_max_left _ _)
                      · intro X
                        show ((Finset.univ.filter (fun σ => max (g' (pull X)) (hid σ (pull X)) ≠ g' (pull X))).card : ℝ) ≤ _
                        set Z := pull X with hZ
                        set Za := Z.filter (fun x => x.2.1.val < m^(x.1.val+1)) with hZa
                        have hcS : (Fintype.card ((Fin K × Fin M) → Fin b) : ℝ) =
                            (b:ℝ) ^ Fintype.card (Fin K × Fin M) := by
                          rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
                        have hρnn : (0:ℝ) ≤ (((b:ℝ)-1)/b)^(b*v) := by
                          have : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
                          apply pow_nonneg; apply div_nonneg <;> linarith
                        by_cases hZc : b^2 * v < Za.card
                        · set blk : Fin K × Fin M × Fin b → Fin K × Fin M := fun x => (x.1, x.2.1) with hblk
                          set Bl := Za.image blk with hBl
                          have hfib : ∀ q ∈ Bl, (Za.filter (fun x => blk x = q)).card ≤ b := by
                            intro q _
                            calc _ ≤ (Finset.univ : Finset (Fin b)).card := by
                                  apply Finset.card_le_card_of_injOn (fun x => x.2.2)
                                  · intro x _; simp
                                  · intro x hx y hy hxy
                                    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
                                    have h1 : blk x = blk y := hx.2.trans hy.2.symm
                                    simp only [hblk, Prod.mk.injEq] at h1
                                    exact Prod.ext h1.1 (Prod.ext h1.2 hxy)
                              _ = b := by simp
                          have hcB := Finset.card_le_mul_card_image Za b hfib
                          have hBc : b * v ≤ Bl.card := by
                            by_contra hh; push Not at hh
                            have h1 : b * Bl.card < b * (b * v) := Nat.mul_lt_mul_of_pos_left hh (by omega)
                            have h2 : b^2 * v = b * (b * v) := by ring
                            have h3 : Za.card ≤ b * Bl.card := hcB
                            rw [h2] at hZc
                            omega
                          obtain ⟨r, hr⟩ : ∃ r : Fin K × Fin M → Fin b, ∀ q ∈ Bl, ∃ x ∈ Za, blk x = q ∧ x.2.2 = r q := by
                            refine ⟨fun q => if h : ∃ x ∈ Za, blk x = q then (Classical.choose h).2.2 else ⟨0, by omega⟩, ?_⟩
                            intro q hq
                            have h : ∃ x ∈ Za, blk x = q := by simpa [hBl] using hq
                            refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
                            simp only [dif_pos h]
                          set T : (Fin K × Fin M) → Finset (Fin b) := fun q =>
                            if q ∈ Bl then Finset.univ.erase (r q) else Finset.univ with hT
                          have hsub : Finset.univ.filter (fun σ => max (g' Z) (hid σ Z) ≠ g' Z) ⊆
                              Fintype.piFinset T := by
                            intro σ hσ
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
                            have hlt : g' Z < hid σ Z := lt_of_not_ge (fun h => hσ (max_eq_left h))
                            have ha := DLa σ Z hlt
                            rw [Fintype.mem_piFinset]
                            intro q
                            simp only [hT]
                            split_ifs with hq
                            · obtain ⟨x, hx, hxq, hxr⟩ := hr q hq
                              rw [Finset.mem_erase]
                              refine ⟨?_, Finset.mem_univ _⟩
                              rw [hZa, Finset.mem_filter] at hx
                              have := ha x hx.1 hx.2
                              rw [← hxr, ← hxq]
                              exact this
                            · exact Finset.mem_univ _
                          have hc1 := Finset.card_le_card hsub
                          rw [Fintype.card_piFinset] at hc1
                          have hTc : ∀ q, ((T q).card : ℝ) = (b:ℝ) * (if q ∈ Bl then ((b:ℝ)-1)/b else 1) := by
                            intro q
                            have hb0 : (b:ℝ) ≠ 0 := by positivity
                            simp only [hT]
                            split_ifs
                            · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                              rw [Nat.cast_sub (by omega)]; field_simp; simp
                            · simp
                          have hprod : ((∏ q, (T q).card : ℕ) : ℝ) =
                              (b:ℝ) ^ Fintype.card (Fin K × Fin M) * (((b:ℝ)-1)/b) ^ Bl.card := by
                            push_cast
                            simp_rw [hTc]
                            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.univ_inter,
                              Finset.prod_const, Finset.card_univ]
                          have hle1 : (((b:ℝ)-1)/b) ^ Bl.card ≤ (((b:ℝ)-1)/b) ^ (b*v) := by
                            have : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
                            apply pow_le_pow_of_le_one _ _ hBc
                            · apply div_nonneg <;> linarith
                            · rw [div_le_one (by linarith)]; linarith
                          calc ((Finset.univ.filter (fun σ => max (g' Z) (hid σ Z) ≠ g' Z)).card : ℝ)
                              ≤ ((∏ q, (T q).card : ℕ) : ℝ) := by exact_mod_cast hc1
                            _ = (b:ℝ) ^ Fintype.card (Fin K × Fin M) * (((b:ℝ)-1)/b) ^ Bl.card := hprod
                            _ ≤ (b:ℝ) ^ Fintype.card (Fin K × Fin M) * (((b:ℝ)-1)/b) ^ (b*v) :=
                              mul_le_mul_of_nonneg_left hle1 (by positivity)
                            _ = _ := by rw [hcS]; ring
                        · have hem : Finset.univ.filter (fun σ => max (g' Z) (hid σ Z) ≠ g' Z) = ∅ := by
                            rw [Finset.filter_eq_empty_iff]
                            intro σ _ hσ
                            have hlt : g' Z < hid σ Z := lt_of_not_ge (fun h => hσ (max_eq_left h))
                            exact hZc (DLb σ Z hlt)
                          rw [hem, Finset.card_empty, Nat.cast_zero]
                          positivity
                      · intro σ Y hY heq
                        have hMK : m^K = M := hM.symm
                        have Qsum : ∀ (s : Fin K) (d : ℝ),
                            ∑ q : Fin M, (if q.val < m^(s.val+1) then d else 0) = (m:ℝ)^(s.val+1) * d := by
                          intro s d
                          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt]
                          rw [min_eq_right]
                          · push_cast; ring
                          · rw [hM]; apply Nat.pow_le_pow_right hm1; have := s.isLt; omega
                        -- upper bound on g'
                        have hg'le : ∀ Z, g' Z ≤ (b:ℝ)^2 * (m:ℝ)^K := by
                          intro Z
                          simp only [hg']
                          apply Finset.sup'_le
                          intro i _
                          calc ∑ x ∈ Z, P i x ≤ ∑ x, P i x :=
                                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => Pnn i x)
                            _ = (b:ℝ)^2 * (m:ℝ)^K := by
                              simp only [hP]
                              rw [Fintype.sum_prod_type]
                              simp_rw [Fintype.sum_prod_type]
                              have : ∀ s : Fin K, (∑ q : Fin M, ∑ r : Fin b,
                                  (if (s, q, r).1 = i ∧ (s, q, r).2.1.val < m^((s, q, r).1.val+1)
                                    then (b:ℝ) * W (s, q, r).1 else 0)) =
                                  if s = i then (b:ℝ)^2 * (m:ℝ)^K else 0 := by
                                intro s
                                by_cases hs : s = i
                                · subst hs; rw [if_pos rfl]; simp only [true_and]
                                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                                  have := Qsum s ((b:ℝ) * ((b:ℝ) * W s))
                                  simp only [apply_ite (fun y : ℝ => (b:ℝ) * y), mul_zero] at this ⊢
                                  rw [this, ← W4 s]; ring
                                · simp [hs]
                              rw [Finset.sum_congr rfl (fun s _ => this s), Finset.sum_ite_eq']
                              simp
                        set Sst : Finset (Fin K × Fin M × Fin b) := Finset.univ.filter
                          (fun x => x.2.1.val < m^(x.1.val+1) ∧ σ (x.1, x.2.1) ≠ x.2.2) with hSst
                        have hpullS : pull (Sst.image e) = Sst := by
                          ext x; simp only [hpull, Finset.mem_filter, Finset.mem_univ, true_and]
                          rw [he.mem_finset_image]
                        have hhidS : hid σ Sst = (K:ℝ) * ((b:ℝ)-1)^2 * (m:ℝ)^K := by
                          simp only [hhid]
                          have e1 : ∑ x ∈ Sst, Hd σ x = ∑ x ∈ Sst, ((b:ℝ)-1) * W x.1 := by
                            apply Finset.sum_congr rfl
                            intro x hx
                            rw [hSst, Finset.mem_filter] at hx
                            simp only [hHd]; rw [if_pos hx.2.1, if_pos hx.2.2]
                          rw [e1, hSst, Finset.sum_filter, Fintype.sum_prod_type]
                          simp_rw [Fintype.sum_prod_type]
                          have : ∀ s : Fin K, (∑ q : Fin M, ∑ r : Fin b,
                              (if (s, q, r).2.1.val < m^((s, q, r).1.val+1) ∧ σ ((s, q, r).1, (s, q, r).2.1) ≠ (s, q, r).2.2
                                then ((b:ℝ)-1) * W (s, q, r).1 else 0)) = ((b:ℝ)-1)^2 * (m:ℝ)^K := by
                            intro s
                            have hin : ∀ q : Fin M, (∑ r : Fin b,
                                (if (s, q, r).2.1.val < m^((s, q, r).1.val+1) ∧ σ ((s, q, r).1, (s, q, r).2.1) ≠ (s, q, r).2.2
                                  then ((b:ℝ)-1) * W (s, q, r).1 else 0)) =
                                if q.val < m^(s.val+1) then ((b:ℝ)-1) * (((b:ℝ)-1) * W s) else 0 := by
                              intro q
                              by_cases hq : q.val < m^(s.val+1)
                              · simp only [hq, true_and, if_pos]
                                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_ne,
                                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
                                  Nat.cast_sub (by omega)]
                                simp
                              · simp [hq]
                            rw [Finset.sum_congr rfl (fun q _ => hin q), Qsum s, ← W4 s]; ring
                          rw [Finset.sum_congr rfl (fun s _ => this s), Finset.sum_const, Finset.card_univ,
                            Fintype.card_fin, nsmul_eq_mul]
                          ring
                        have h1 := hY.2 (Sst.image e) (Finset.subset_univ _)
                        simp only at h1 heq
                        rw [heq, hpullS] at h1
                        have h2 : (K:ℝ) * ((b:ℝ)-1)^2 * (m:ℝ)^K ≤ max (g' Sst) (hid σ Sst) := by
                          rw [← hhidS]; exact le_max_right _ _
                        have h3 := hg'le (pull Y)
                        have hmK : (0:ℝ) < (m:ℝ)^K := by positivity
                        have h4 : (1/α) * ((K:ℝ) * ((b:ℝ)-1)^2 * (m:ℝ)^K) ≤ (b:ℝ)^2 * (m:ℝ)^K :=
                          le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (h1.trans h3)
                        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hα] at h4
                        have h5 : α * (b:ℝ)^2 * (m:ℝ)^K < K * ((b:ℝ)-1)^2 * (m:ℝ)^K := mul_lt_mul_of_pos_right hαb hmK
                        have h6 : (b:ℝ)^2 * (m:ℝ)^K * α = α * (b:ℝ)^2 * (m:ℝ)^K := by ring
                        linarith
                    have AB : ∀ (n : ℕ) (Sig : Type) [Fintype Sig] [Nonempty Sig] (F : Sig → Finset (Fin n) → ℝ)
                        (g : Finset (Fin n) → ℝ) (α ρ B : ℝ),
                        (∀ X, ((Finset.univ.filter (fun σ => F σ X ≠ g X)).card : ℝ) ≤ ρ * Fintype.card Sig) →
                        (∀ σ Y, IsMaximizerApprox Finset.univ α (F σ) Y → F σ Y ≠ g Y) → ρ < 1 → 0 < B →
                        4 * B * ρ ≤ 1 →
                        ∀ A : RandomizedProg (Fin n) (Finset (Fin n)),
                          (∀ f ∈ (PMF.map F (PMF.uniformOfFintype Sig)).support, ∀ p ∈ A.support,
                            IsMaximizerApprox Finset.univ α f (run f p).1) →
                          ∀ δ : ℝ, 0 < δ → δ < 1 →
                            1 - δ ≤ ∑' f, ((PMF.map F (PMF.uniformOfFintype Sig)) f).toReal *
                              ∑' p, (A p).toReal * if δ * B ≤ queries f p then 1 else 0 := by
                      intro n
                      have L1 : ∀ (p : OracleProg (Fin n) (Finset (Fin n))) (f g : Finset (Fin n) → ℝ) (T : ℕ),
                          (∀ q ∈ (trace g p).take T, f q.1 = g q.1) → (trace f p).take T = (trace g p).take T := by
                        intro p
                        induction p with
                        | ret a => intro f g T _; simp [trace]
                        | query X k ih =>
                          intro f g T h
                          cases T with
                          | zero => simp
                          | succ T =>
                            have hX : f X = g X := h (X, g X) (by simp [trace])
                            simp only [trace, List.take_succ_cons, hX]
                            congr 1
                            apply ih
                            intro q hq
                            exact h q (by simp [trace, hq])
                        | step p ih => intro f g T h; simp only [trace] at h ⊢; exact ih f g T h
                      have L2 : ∀ (p : OracleProg (Fin n) (Finset (Fin n))) (f g : Finset (Fin n) → ℝ),
                          (∀ q ∈ trace g p, f q.1 = g q.1) → (run f p).1 = (run g p).1 := by
                        intro p
                        induction p with
                        | ret a => intro f g _; simp [run]
                        | query X k ih =>
                          intro f g h
                          have hX : f X = g X := h (X, g X) (by simp [trace])
                          simp only [run, hX]
                          apply ih
                          intro q hq
                          exact h q (by simp [trace, hq])
                        | step p ih => intro f g h; simp only [trace] at h; simp only [run]; exact ih f g h
                      have L3 : ∀ (p : OracleProg (Fin n) (Finset (Fin n))) (f g : Finset (Fin n) → ℝ),
                          trace f p = [] → trace g p = [] := by
                        intro p
                        induction p with
                        | ret a => intro f g _; simp [trace]
                        | query X k ih => intro f g h; simp [trace] at h
                        | step p ih => intro f g h; simp only [trace] at h ⊢; exact ih f g h
                      have BC : ∀ (Sig : Type) [Fintype Sig] (F : Sig → Finset (Fin n) → ℝ) (g : Finset (Fin n) → ℝ)
                          (α Vr : ℝ), (∀ X, ((Finset.univ.filter (fun σ => F σ X ≠ g X)).card : ℝ) ≤ Vr) →
                          (∀ σ Y, IsMaximizerApprox Finset.univ α (F σ) Y → F σ Y ≠ g Y) →
                          ∀ p : OracleProg (Fin n) (Finset (Fin n)),
                          (∀ σ, IsMaximizerApprox Finset.univ α (F σ) (run (F σ) p).1) → ∀ T : ℕ,
                          ((Finset.univ.filter (fun σ => queries (F σ) p < T)).card : ℝ) ≤ (T + 1) * Vr := by
                        intro Sig _ F g α Vr hV hgood p hp T
                        classical
                        have hsub : Finset.univ.filter (fun σ => queries (F σ) p < T) ⊆
                            (((trace g p).take T).toFinset.biUnion
                              (fun q => Finset.univ.filter (fun σ => F σ q.1 ≠ g q.1))) ∪
                            Finset.univ.filter (fun σ => F σ (run g p).1 ≠ g (run g p).1) := by
                          intro σ hσ
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
                          by_cases hq : ∃ q ∈ (trace g p).take T, F σ q.1 ≠ g q.1
                          · obtain ⟨q, hq1, hq2⟩ := hq
                            apply Finset.mem_union_left
                            simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
                            exact ⟨q, hq1, hq2⟩
                          · push Not at hq
                            have h1 := L1 p (F σ) g T hq
                            have hlen : (trace (F σ) p).length < T := hσ
                            rw [List.take_of_length_le hlen.le] at h1
                            have hlen2 : (trace g p).length < T := by
                              have := congrArg List.length h1
                              rw [List.length_take] at this
                              omega
                            rw [List.take_of_length_le hlen2.le] at hq
                            have h2 := L2 p (F σ) g hq
                            apply Finset.mem_union_right
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                            have := hp σ
                            rw [h2] at this
                            exact hgood σ _ this
                        have hc := Finset.card_le_card hsub
                        have hc2 := (Finset.card_union_le _ _).trans' hc
                        have hc3 : ((((trace g p).take T).toFinset.biUnion
                              (fun q => Finset.univ.filter (fun σ => F σ q.1 ≠ g q.1))).card : ℝ) ≤ T * Vr := by
                          have := Finset.card_biUnion_le (s := ((trace g p).take T).toFinset)
                            (t := fun q => Finset.univ.filter (fun σ => F σ q.1 ≠ g q.1))
                          have h' : (((trace g p).take T).toFinset.card : ℝ) ≤ T := by
                            have := List.toFinset_card_le ((trace g p).take T)
                            have h2 := List.length_take_le T (trace g p)
                            exact_mod_cast this.trans h2
                          have hVnn : 0 ≤ Vr := le_trans (by positivity) (hV ∅)
                          calc _ ≤ ((∑ q ∈ ((trace g p).take T).toFinset,
                                  (Finset.univ.filter (fun σ => F σ q.1 ≠ g q.1)).card : ℕ) : ℝ) := by exact_mod_cast this
                            _ = ∑ q ∈ ((trace g p).take T).toFinset,
                                  ((Finset.univ.filter (fun σ => F σ q.1 ≠ g q.1)).card : ℝ) := by push_cast; rfl
                            _ ≤ ∑ q ∈ ((trace g p).take T).toFinset, Vr := Finset.sum_le_sum (fun q _ => hV q.1)
                            _ = (((trace g p).take T).toFinset.card : ℝ) * Vr := by simp
                            _ ≤ T * Vr := mul_le_mul_of_nonneg_right h' hVnn
                        have hc4 := hV (run g p).1
                        calc ((Finset.univ.filter (fun σ => queries (F σ) p < T)).card : ℝ)
                            ≤ ((((trace g p).take T).toFinset.biUnion
                              (fun q => Finset.univ.filter (fun σ => F σ q.1 ≠ g q.1))).card : ℝ) +
                              ((Finset.univ.filter (fun σ => F σ (run g p).1 ≠ g (run g p).1)).card : ℝ) := by
                              exact_mod_cast hc2
                          _ ≤ T * Vr + Vr := add_le_add hc3 hc4
                          _ = (T + 1) * Vr := by ring

                      have AB : ∀ (Sig : Type) [Fintype Sig] [Nonempty Sig] (F : Sig → Finset (Fin n) → ℝ)
                          (g : Finset (Fin n) → ℝ) (α ρ B : ℝ),
                          (∀ X, ((Finset.univ.filter (fun σ => F σ X ≠ g X)).card : ℝ) ≤ ρ * Fintype.card Sig) →
                          (∀ σ Y, IsMaximizerApprox Finset.univ α (F σ) Y → F σ Y ≠ g Y) → ρ < 1 → 0 < B →
                          4 * B * ρ ≤ 1 →
                          ∀ A : RandomizedProg (Fin n) (Finset (Fin n)),
                            (∀ f ∈ (PMF.map F (PMF.uniformOfFintype Sig)).support, ∀ p ∈ A.support,
                              IsMaximizerApprox Finset.univ α f (run f p).1) →
                            ∀ δ : ℝ, 0 < δ → δ < 1 →
                              1 - δ ≤ ∑' f, ((PMF.map F (PMF.uniformOfFintype Sig)) f).toReal *
                                ∑' p, (A p).toReal * if δ * B ≤ queries f p then 1 else 0 := by
                        intro Sig _ _ F g α ρ B hV hgood hρ hB hBρ A hA δ hδ0 hδ1
                        classical
                        set c : ℝ := (Fintype.card Sig : ℝ) with hc
                        have hcpos : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
                        have hρ0 : 0 ≤ ρ := by
                          have := hV ∅
                          by_contra h
                          push Not at h
                          have : ρ * c < 0 := mul_neg_of_neg_of_pos h hcpos
                          have h1 : (0:ℝ) ≤ ((Finset.univ.filter (fun σ => F σ ∅ ≠ g ∅)).card : ℝ) := Nat.cast_nonneg _
                          linarith
                        -- bad count per program
                        have hbad : ∀ p ∈ A.support,
                            ((Finset.univ.filter (fun σ => ¬ (δ * B ≤ queries (F σ) p))).card : ℝ) ≤ δ * c := by
                          intro p hpA
                          have hp : ∀ σ, IsMaximizerApprox Finset.univ α (F σ) (run (F σ) p).1 := by
                            intro σ
                            apply hA (F σ) _ p hpA
                            rw [PMF.support_map]
                            exact ⟨σ, by simp, rfl⟩
                          by_cases hT : δ * B ≤ 1
                          · have hempty : Finset.univ.filter (fun σ => ¬ (δ * B ≤ queries (F σ) p)) = ∅ := by
                              rw [Finset.filter_eq_empty_iff]
                              intro σ0 _ h0
                              push Not at h0
                              have hq0 : queries (F σ0) p = 0 := by
                                have h1 : (queries (F σ0) p : ℝ) < 1 := lt_of_lt_of_le h0 hT
                                have h2 : queries (F σ0) p < 1 := by exact_mod_cast h1
                                omega
                              have htr : trace (F σ0) p = [] := List.length_eq_zero_iff.mp hq0
                              have hall : Finset.univ.filter (fun σ => F σ (run (F σ0) p).1 ≠ g (run (F σ0) p).1)
                                  = Finset.univ := by
                                rw [Finset.filter_eq_self]
                                intro σ _
                                have hr := L2 p (F σ) (F σ0) (by rw [htr]; simp)
                                have := hp σ
                                rw [hr] at this
                                exact hgood σ _ this
                              have := hV (run (F σ0) p).1
                              rw [hall, Finset.card_univ] at this
                              have h7 : c ≤ ρ * c := this
                              have h8 : ρ * c < 1 * c := mul_lt_mul_of_pos_right hρ hcpos
                              linarith
                            rw [hempty]; simp; positivity
                          · push Not at hT
                            set T : ℕ := ⌈δ * B⌉₊ with hTdef
                            have hfeq : Finset.univ.filter (fun σ => ¬ (δ * B ≤ queries (F σ) p)) =
                                Finset.univ.filter (fun σ => queries (F σ) p < T) := by
                              ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
                              rw [hTdef, Nat.lt_ceil]
                            rw [hfeq]
                            have h1 := BC Sig F g α (ρ * c) hV hgood p hp T
                            have hT1 : (T : ℝ) < δ * B + 1 := Nat.ceil_lt_add_one (by positivity)
                            calc _ ≤ ((T : ℝ) + 1) * (ρ * c) := h1
                              _ ≤ (4 * (δ * B)) * (ρ * c) := by
                                apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
                              _ = δ * c * (4 * B * ρ) := by ring
                              _ ≤ δ * c * 1 := by apply mul_le_mul_of_nonneg_left hBρ; positivity
                              _ = δ * c := by ring
                        -- rewrite the outer sum
                        have hD : ∀ f, ((PMF.map F (PMF.uniformOfFintype Sig)) f).toReal =
                            ∑ σ, if f = F σ then c⁻¹ else 0 := by
                          intro f
                          rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
                          · apply Finset.sum_congr rfl
                            intro σ _
                            split_ifs <;> simp [PMF.uniformOfFintype_apply, hc]
                          · intro σ _; split_ifs <;> simp [PMF.uniformOfFintype_apply]
                        have hsumA : Summable (fun p => (A p).toReal) := ENNReal.summable_toReal (PMF.tsum_coe_ne_top A)
                        have hsumI : ∀ f, Summable (fun p => (A p).toReal * if δ * B ≤ queries f p then 1 else 0) := by
                          intro f
                          apply Summable.of_nonneg_of_le (fun p => by positivity) _ hsumA
                          intro p; split_ifs <;> simp
                        have hA1 : ∑' p, (A p).toReal = 1 := by
                          rw [← ENNReal.tsum_toReal_eq (fun p => PMF.apply_ne_top A p), PMF.tsum_coe]; simp
                        have hout : ∀ h : (Finset (Fin n) → ℝ) → ℝ,
                            ∑' f, ((PMF.map F (PMF.uniformOfFintype Sig)) f).toReal * h f =
                            ∑ σ, c⁻¹ * h (F σ) := by
                          intro h
                          have e1 : ∀ f, ((PMF.map F (PMF.uniformOfFintype Sig)) f).toReal * h f =
                              ∑ σ, (if f = F σ then c⁻¹ * h (F σ) else 0) := by
                            intro f
                            rw [hD, Finset.sum_mul]
                            apply Finset.sum_congr rfl
                            intro σ _
                            by_cases hf : f = F σ
                            · rw [if_pos hf, if_pos hf, hf]
                            · rw [if_neg hf, if_neg hf, zero_mul]
                          rw [tsum_congr e1, Summable.tsum_finsetSum]
                          · apply Finset.sum_congr rfl; intro σ _
                            exact tsum_ite_eq (F σ) (fun _ => c⁻¹ * h (F σ))
                          · intro σ _
                            exact (hasSum_ite_eq (F σ) (c⁻¹ * h (F σ))).summable
                        rw [hout (fun f => ∑' p, (A p).toReal * if δ * B ≤ queries f p then 1 else 0)]
                        have hswap : ∑ σ, c⁻¹ * (∑' p, (A p).toReal * if δ * B ≤ queries (F σ) p then 1 else 0)
                            = ∑' p, ∑ σ, c⁻¹ * ((A p).toReal *
                            if δ * B ≤ queries (F σ) p then 1 else 0) := by
                          rw [Summable.tsum_finsetSum]
                          · apply Finset.sum_congr rfl; intro σ _
                            rw [tsum_mul_left]
                          · intro σ _; exact (hsumI (F σ)).mul_left _
                        rw [hswap]
                        calc 1 - δ = ∑' p, (A p).toReal * (1 - δ) := by rw [tsum_mul_right, hA1, one_mul]
                          _ ≤ _ := by
                            apply Summable.tsum_le_tsum _ (hsumA.mul_right _)
                            · apply summable_sum; intro σ _; exact (hsumI (F σ)).mul_left _
                            intro p
                            by_cases hpA : p ∈ A.support
                            · have hb := hbad p hpA
                              have hsplit := Finset.card_filter_add_card_filter_not
                                (s := (Finset.univ : Finset Sig)) (fun σ => δ * B ≤ queries (F σ) p)
                              have hgoodc : ∑ σ, c⁻¹ * ((A p).toReal * if δ * B ≤ queries (F σ) p then 1 else 0) =
                                  c⁻¹ * (A p).toReal *
                                    ((Finset.univ.filter (fun σ => δ * B ≤ queries (F σ) p)).card : ℝ) := by
                                rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]; ring
                              rw [hgoodc]
                              have hcard : ((Finset.univ.filter (fun σ => δ * B ≤ queries (F σ) p)).card : ℝ) ≥
                                  c * (1 - δ) := by
                                have : ((Finset.univ.filter (fun σ => δ * B ≤ queries (F σ) p)).card : ℝ) +
                                    ((Finset.univ.filter (fun σ => ¬ δ * B ≤ queries (F σ) p)).card : ℝ) = c := by
                                  rw [hc, ← Finset.card_univ]; exact_mod_cast hsplit
                                have e9 : c * (1 - δ) = c - δ * c := by ring
                                linarith
                              have hAp : 0 ≤ (A p).toReal := by positivity
                              calc (A p).toReal * (1 - δ) = c⁻¹ * (A p).toReal * (c * (1 - δ)) := by
                                    field_simp
                                _ ≤ _ := by apply mul_le_mul_of_nonneg_left hcard; positivity
                            · have : A p = 0 := by simpa [PMF.mem_support_iff] using hpA
                              simp [this]
                      exact AB
                    intro k hk ε hε hεk
                    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
                    have hK2 : 2 ≤ K := by omega
                    have hαeq : ((K + 1 : ℕ) : ℝ) - 1 - ε = (K:ℝ) - ε := by push_cast; ring
                    have hεK : ε < K := by push_cast at hεk; linarith
                    set b : ℕ := ⌈2 * (K:ℝ) / ε⌉₊ + 2 with hbdef
                    have hb2 : 2 ≤ b := by omega
                    have hbε : 2 * (K:ℝ) < ε * b := by
                      have h1 : 2 * (K:ℝ) / ε ≤ ⌈2 * (K:ℝ) / ε⌉₊ := Nat.le_ceil _
                      have h2 : (b:ℝ) = ⌈2 * (K:ℝ) / ε⌉₊ + 2 := by rw [hbdef]; push_cast; ring
                      rw [div_le_iff₀ hε] at h1
                      have e1 : ε * (b:ℝ) = (⌈2 * (K:ℝ) / ε⌉₊ : ℝ) * ε + 2 * ε := by rw [h2]; ring
                      linarith
                    have hαb : ((K:ℝ) - ε) * (b:ℝ)^2 < K * ((b:ℝ)-1)^2 := by
                      have : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
                      have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
                      have h3 : 2 * (K:ℝ) * b < ε * b * b := mul_lt_mul_of_pos_right hbε hb0
                      have e : (K:ℝ) * ((b:ℝ)-1)^2 - ((K:ℝ)-ε) * (b:ℝ)^2 = ε * b * b - 2 * K * b + K := by ring
                      linarith
                    set A0 : ℕ := K * b * (b^3)^K with hA0
                    set L : ℝ := max (A0:ℝ) 6 with hL
                    refine ⟨((K + 1 : ℕ) : ℝ)⁻¹, 1/2, by positivity, by norm_num, ⌈L ^ (K+1)⌉₊, ?_⟩
                    intro n hn
                    set x : ℝ := Real.rpow n ((K + 1 : ℕ) : ℝ)⁻¹ with hx
                    have hL0 : 0 ≤ L := le_trans (by norm_num) (le_max_right _ _)
                    have hxL : L ≤ x := by
                      have h1 : L ^ (K+1) ≤ (n:ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
                      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0:ℝ) ≤ ((K + 1 : ℕ) : ℝ)⁻¹)
                      rw [Real.pow_rpow_inv_natCast hL0 (by omega)] at h2
                      exact h2
                    have hx6 : 6 ≤ x := le_trans (le_max_right _ _) hxL
                    have hxA : (A0:ℝ) ≤ x := le_trans (le_max_left _ _) hxL
                    have hx0 : 0 ≤ x := by linarith
                    have hxn : x ^ (K+1) = n := by
                      rw [hx]; exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
                    set v : ℕ := ⌊x⌋₊ with hv
                    have hvx : (v:ℝ) ≤ x := Nat.floor_le hx0
                    have hvx2 : x < v + 1 := Nat.lt_floor_add_one x
                    have hv1 : 1 ≤ v := by
                      have : (1:ℝ) < v + 1 := by linarith
                      have : (0:ℝ) < v := by linarith
                      exact_mod_cast this
                    have hsize : K * (b^3*v)^K * b ≤ n := by
                      have h1 : ((K * (b^3*v)^K * b : ℕ) : ℝ) = (A0:ℝ) * (v:ℝ)^K := by
                        rw [hA0]; push_cast; ring
                      have h2 : (A0:ℝ) * (v:ℝ)^K ≤ x * x^K :=
                        mul_le_mul hxA (pow_le_pow_left₀ (by positivity) hvx K) (by positivity) hx0
                      have h3 : x * x^K = n := by rw [← hxn]; ring
                      have : ((K * (b^3*v)^K * b : ℕ) : ℝ) ≤ n := by rw [h1]; linarith
                      exact_mod_cast this
                    obtain ⟨Sig, _, _, F, g, hXOS, hV, hgood⟩ :=
                      KEY K b v n (by omega) hb2 hv1 hsize ((K:ℝ) - ε) (by linarith) hαb
                    clear KEY
                    refine ⟨PMF.map F (PMF.uniformOfFintype Sig), ?_, ?_⟩
                    · intro f hf
                      rw [PMF.support_map] at hf
                      obtain ⟨σ, _, rfl⟩ := hf
                      exact hXOS σ
                    · intro A hA δ hδ0 hδ1
                      rw [hαeq] at hA
                      have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
                      have hρb : (((b:ℝ)-1)/b)^b ≤ 1/2 := by
                        have h1 : ((b:ℝ)-1)/b = 1 + (-1/b) := by field_simp; ring
                        have h2 : ((b:ℝ)-1)/b ≤ Real.exp (-1/b) := by rw [h1]; linarith [Real.add_one_le_exp (-1/(b:ℝ))]
                        have h3 : (0:ℝ) ≤ ((b:ℝ)-1)/b := div_nonneg (by linarith) (by linarith)
                        have h4 := pow_le_pow_left₀ h3 h2 b
                        rw [← Real.exp_nat_mul] at h4
                        have h5 : (b:ℝ) * (-1/b) = -1 := by field_simp
                        rw [h5, Real.exp_neg] at h4
                        have h6 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
                        have h7 : (Real.exp 1)⁻¹ ≤ 1/2 := by
                          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
                        linarith
                      have hρ0 : (0:ℝ) ≤ ((b:ℝ)-1)/b := div_nonneg (by linarith) (by linarith)
                      have hρv : (((b:ℝ)-1)/b)^(b*v) ≤ (1/2)^v := by
                        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hρb v
                      have hρlt : (((b:ℝ)-1)/b)^(b*v) < 1 := by
                        have : ((1:ℝ)/2)^v < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
                        linarith
                      have hB0 : 0 < Real.rpow 2 (1/2 * Real.rpow n ((K + 1 : ℕ) : ℝ)⁻¹) := by
                        show 0 < (2:ℝ) ^ (1/2 * Real.rpow n ((K + 1 : ℕ) : ℝ)⁻¹); positivity
                      have h4B : 4 * Real.rpow 2 (1/2 * Real.rpow n ((K + 1 : ℕ) : ℝ)⁻¹) *
                          (((b:ℝ)-1)/b)^(b*v) ≤ 1 := by
                        rw [← hx]
                        have e1 : (4:ℝ) * Real.rpow 2 (1/2 * x) = (2:ℝ) ^ (2 + 1/2 * x) := by
                          show (4:ℝ) * (2:ℝ) ^ (1/2 * x) = _
                          rw [Real.rpow_add (by norm_num)]; norm_num
                        have e2 : ((1:ℝ)/2)^v = ((2:ℝ) ^ (v:ℝ))⁻¹ := by
                          rw [Real.rpow_natCast]; rw [one_div, inv_pow]
                        have e3 : (2:ℝ) ^ (2 + 1/2 * x) ≤ (2:ℝ) ^ (v:ℝ) := by
                          rw [Real.rpow_le_rpow_left_iff (by norm_num)]; linarith
                        rw [e1]
                        calc (2:ℝ) ^ (2 + 1/2 * x) * (((b:ℝ)-1)/b)^(b*v) ≤ (2:ℝ) ^ (v:ℝ) * ((1:ℝ)/2)^v :=
                              mul_le_mul e3 hρv (by positivity) (by positivity)
                          _ = 1 := by rw [e2]; exact mul_inv_cancel₀ (by positivity)
                      exact AB n Sig F g ((K:ℝ) - ε) _ _ hV hgood hρlt hB0 h4B A hA δ hδ0 hδ1
