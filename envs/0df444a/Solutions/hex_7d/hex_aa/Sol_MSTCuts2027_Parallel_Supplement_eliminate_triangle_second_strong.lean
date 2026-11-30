-- Prove2me | solution 1 for MSTCuts2027.Parallel.Supplement.eliminate_triangle_second_strong
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:12:50.919538+00:00
-- url     : https://prove2.me/submissions/5a7d2a96-ebc1-4adc-813a-cf22ccca3a89

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_a0.hex_58.Def_MSTCuts2027_Parallel_Supplement_SecondCutModel
import Definitions.hex_a9.hex_13.Def_MSTCuts2027_Parallel_Supplement_SecondAlgorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants

import Theorems.hex_9c.hex_89.Thm_MSTCuts2027_Parallel_Supplement_second_mincut_type1
import Theorems.hex_1c.hex_5f.Thm_MSTCuts2027_Parallel_Supplement_second_mincut_type2

open MSTCuts2027.Parallel MSTCuts2027.Parallel.Supplement

/-- The vertex written by a branch of Algorithm 5 testing the cut at `p`. -/
private def bval (mem : ℕ → ℤ) (p x u v : ℕ) : ℤ :=
  if (mem (p + x) = 0 ↔ mem (p + u) = 0) then (v : ℤ) else (u : ℤ)

private theorem branch_spec {n : ℕ} (P : Oracle ℝ n) (σ : Store ℝ) (hσ : IsReady n σ)
    (args : List ℤ) (S : Finset Loc) (k x u v p dest : ℕ)
    (hk : args.getD k 0 = p) (h0 : args.getD 0 0 = x) (h1 : args.getD 1 0 = u)
    (h2 : args.getD 2 0 = v) (h7 : args.getD 7 0 = dest)
    (hx : x < n) (hu : u < n) (hv : v < n) (hp : p + n ≤ wordBound n) (hd : dest ≤ wordBound n)
    (hS1 : Loc.word (p + x) ∈ S) (hS2 : Loc.word (p + u) ∈ S) :
    Spec (machine P) elim2Program (elim2Branch (.var k)) σ (frame args)
      (fun o => o.work ≤ 2 ∧ o.depth ≤ 2 ∧ o.store.mem dest = bval σ.mem p x u v) := by
  have ev : ∀ (i m : ℕ), args.getD i 0 = (m : ℤ) → m ≤ wordBound n →
      EvalTo (machine P) σ (frame args) (.var i) (m : ℤ) S := fun i m h hm => evalTo_natVar h hm
  have hpx : EvalTo (machine P) σ (frame args) (.add (.var k) (.var 0)) ((p + x : ℕ) : ℤ) S :=
    evalTo_natAdd (ev k p hk (by omega)) (ev 0 x h0 (by omega)) (by simp [machine]; omega)
  have hpu : EvalTo (machine P) σ (frame args) (.add (.var k) (.var 1)) ((p + u : ℕ) : ℤ) S :=
    evalTo_natAdd (ev k p hk (by omega)) (ev 1 u h1 (by omega)) (by simp [machine]; omega)
  have r1 := evalTo_read hpx (by simp [machine]; omega) hS1 (hσ.2 _)
  have r2 := evalTo_read hpu (by simp [machine]; omega) hS2 (hσ.2 _)
  have z := evalTo_natConst (M := machine P) (σ := σ) (vars := frame args) (S := S) 0 (Nat.zero_le _)
  have c := evalTo_eq (evalTo_eq r1 z) (evalTo_eq r2 z)
  refine spec_ite c ?_
  by_cases hc : (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0)
  · have : (if (if σ.mem (p + x) = ((0:ℕ):ℤ) then (1:ℤ) else 0) =
        (if σ.mem (p + u) = ((0:ℕ):ℤ) then 1 else 0) then (1:ℤ) else 0) ≠ 0 := by
      simp only [Nat.cast_zero]; by_cases h1 : σ.mem (p + x) = 0 <;> simp_all
    rw [if_pos this]
    refine spec_write (ev 7 dest h7 hd) hd (ev 2 v h2 (by omega)) ?_
    intro r _ r' _
    refine ⟨le_refl _, le_refl _, ?_⟩
    simp [bval, hc]
  · have : ¬ (if (if σ.mem (p + x) = ((0:ℕ):ℤ) then (1:ℤ) else 0) =
        (if σ.mem (p + u) = ((0:ℕ):ℤ) then 1 else 0) then (1:ℤ) else 0) ≠ 0 := by
      simp only [Nat.cast_zero]; by_cases h1 : σ.mem (p + x) = 0 <;> simp_all
    rw [if_neg this]
    refine spec_write (ev 7 dest h7 hd) hd (ev 1 u h1 (by omega)) ?_
    intro r _ r' _
    refine ⟨le_refl _, le_refl _, ?_⟩
    simp [bval, hc]

private theorem prog_spec {n : ℕ} (P : Oracle ℝ n) (σ : Store ℝ) (hσ : IsReady n σ)
    (x u v p₁ p₂ ruv rxu dest : ℕ) (hx : x < n) (hu : u < n) (hv : v < n)
    (hp1 : p₁ + n ≤ wordBound n) (hp2 : p₂ + n ≤ wordBound n)
    (hr1 : ruv ≤ wordBound n) (hr2 : rxu ≤ wordBound n) (hd : dest ≤ wordBound n) :
    ∃ o : Outcome ℝ,
      Halts (machine P) elim2Program 0
        [(x : ℤ), (u : ℤ), (v : ℤ), (p₁ : ℤ), (p₂ : ℤ), (ruv : ℤ), (rxu : ℤ), (dest : ℤ)] σ o ∧
      o.work ≤ 3 ∧ o.depth ≤ 3 ∧
      o.store.mem dest = if σ.rmem ruv ≤ σ.rmem rxu then bval σ.mem p₂ x u v
        else bval σ.mem p₁ x u v := by
  apply spec_of_halts (body := elim2Body) rfl
  set args : List ℤ := [(x : ℤ), (u : ℤ), (v : ℤ), (p₁ : ℤ), (p₂ : ℤ), (ruv : ℤ), (rxu : ℤ), (dest : ℤ)]
  set S : Finset Loc := {Loc.real ruv, Loc.real rxu, Loc.word (p₁ + x), Loc.word (p₁ + u),
    Loc.word (p₂ + x), Loc.word (p₂ + u)}
  have c := evalTo_rle (M := machine P) (σ := σ) (vars := frame args) (S := S)
    (evalTo_natVar (i := 5) (k := ruv) rfl hr1) (evalTo_natVar (i := 6) (k := rxu) rfl hr2)
    hr1 hr2 (by simp [S]) (by simp [S])
  refine spec_ite c ?_
  by_cases hc : σ.rmem ruv ≤ σ.rmem rxu
  · rw [if_pos (by simp [hc])]
    refine Spec.mono (branch_spec P σ hσ args S 4 x u v p₂ dest rfl rfl rfl rfl rfl hx hu hv hp2 hd
      (by simp [S]) (by simp [S])) ?_
    rintro o ⟨hw, hdp, hm⟩ r _
    exact ⟨by simp only; omega, by simp only; omega, by simp only [hm, if_pos hc]⟩
  · rw [if_neg (by simp [hc])]
    refine Spec.mono (branch_spec P σ hσ args S 3 x u v p₁ dest rfl rfl rfl rfl rfl hx hu hv hp1 hd
      (by simp [S]) (by simp [S])) ?_
    rintro o ⟨hw, hdp, hm⟩ r _
    exact ⟨by simp only; omega, by simp only; omega, by simp only [hm, if_neg hc]⟩

section aux
variable {V : Type} [Fintype V]

private theorem lam_le' (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v) :
    lam F u v ≤ F C :=
  csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, h, rfl⟩

private theorem lam_eq' (F : Finset V → ℝ) {u v : V} {C : Finset V} (hC : IsMincut F u v C) :
    lam F u v = F C := by
  apply le_antisymm (lam_le' F hC.1)
  apply le_csInf (s := F '' {D : Finset V | Separates D u v}) ⟨F C, C, hC.1, rfl⟩
  rintro y ⟨D, hD, rfl⟩
  exact hC.2 D hD

private theorem lam2_le' (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v)
    (h' : lam F u v < F C) : lam2 F u v ≤ F C :=
  csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, ⟨h, h'⟩, rfl⟩

private theorem exists_second [DecidableEq V] (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v)
    (h' : lam F u v < F C) : ∃ D, IsSecondMincut F u v D ∧ F D = lam2 F u v := by
  classical
  have hs : ({D : Finset V | Separates D u v ∧ lam F u v < F D} : Set (Finset V)).Nonempty :=
    ⟨C, h, h'⟩
  obtain ⟨D, hD, hm⟩ := Set.exists_min_image _ F (Set.toFinite _) hs
  refine ⟨D, ⟨hD.1, hD.2, fun C' h1 h2 => hm C' ⟨h1, h2⟩⟩, ?_⟩
  apply le_antisymm
  · apply le_csInf (s := F '' {D : Finset V | Separates D u v ∧ lam F u v < F D}) ⟨F D, D, hD, rfl⟩
    rintro y ⟨D', hD', rfl⟩
    exact hm D' hD'
  · exact lam2_le' F hD.1 hD.2

private theorem sep_swap {D : Finset V} {x u v : V} (h1 : Separates D x v) (h2 : ¬ Separates D u v) :
    Separates D x u := by
  unfold Separates at *; tauto

private theorem sep_swap' {D : Finset V} {x u v : V} (h1 : Separates D x u) (h2 : ¬ Separates D u v) :
    Separates D x v := by
  unfold Separates at *; tauto

private theorem second_val [DecidableEq V] (F : Finset V → ℝ) {u v : V} {D : Finset V}
    (hD : IsSecondMincut F u v D) : F D = lam2 F u v := by
  apply le_antisymm _ (lam2_le' F hD.1 hD.2.1)
  apply le_csInf (s := F '' {C : Finset V | Separates C u v ∧ lam F u v < F C})
    ⟨F D, D, ⟨hD.1, hD.2.1⟩, rfl⟩
  rintro y ⟨C, hC, rfl⟩
  exact hD.2.2 C hC.1 hC.2

private theorem exists_second_of [DecidableEq V] (F : Finset V → ℝ) (hS : SecondMincutsExist F)
    {u v : V} (h : u ≠ v) : ∃ D, IsSecondMincut F u v D := by
  obtain ⟨C, h1, h2⟩ := hS u v h
  obtain ⟨D, hD, -⟩ := exists_second F h1 h2
  exact ⟨D, hD⟩

private theorem sep_ne {C : Finset V} {u v : V} (h : Separates C u v) : u ≠ v := by
  rintro rfl; unfold Separates at h; tauto

private theorem isMincut_swap [DecidableEq V] {F : Finset V → ℝ} {u v : V} {C : Finset V} (h : IsMincut F u v C) :
    IsMincut F v u C :=
  ⟨(separates_comm C u v).1 h.1, fun C' h' => h.2 C' ((separates_comm C' u v).2 h')⟩

private theorem isSecond_swap [DecidableEq V] {F : Finset V → ℝ} {u v : V} {C : Finset V}
    (h : IsSecondMincut F u v C) : IsSecondMincut F v u C :=
  ⟨(separates_comm C u v).1 h.1, by rw [lam_comm]; exact h.2.1,
    fun C' h1 h2 => h.2.2 C' ((separates_comm C' u v).2 h1) (by rw [lam_comm]; exact h2)⟩

private theorem side_swap {C : Finset V} {x u v : V} (h : Separates C u v) (hs : ¬ (x ∈ C ↔ u ∈ C)) :
    (x ∈ C ↔ v ∈ C) := by
  unfold Separates at h; tauto

end aux

private theorem core1 {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    (hF : IsSymmetricCutFunction F) (hS : SecondMincutsExist F) {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hlt : lam F x u < lam F u v) (heq : lam F x u = lam F x v)
    (C : Finset V) (hC : IsMincut F u v C) (hside : x ∈ C ↔ u ∈ C) :
    lam2 F x v ≤ lam2 F x u ∧ lam2 F x v ≤ lam2 F u v ∧
      (IsSecondMincut F x v C ∨ ∀ D, IsSecondMincut F x u D → IsSecondMincut F x v D) := by
  obtain ⟨Duv, hDuv⟩ := exists_second_of F hS (sep_ne hC.1)
  have hlam2uv : lam F u v < lam2 F u v := by rw [← second_val F hDuv]; exact hDuv.2.1
  obtain ⟨Dxu, hDxu⟩ := exists_second_of F hS hxu
  rcases second_mincut_type1 F hF u v x hxu hxv hlt heq C hC hside with
    ⟨⟨hA1, hA2⟩, -⟩ | ⟨⟨hB1, hB2⟩, -⟩
  · refine ⟨?_, by rw [hA1]; exact hlam2uv.le, Or.inl hA2⟩
    rw [← second_val F hDxu]
    by_cases hs : Separates Dxu u v
    · rw [hA1]; exact lam_le' F hs
    · exact lam2_le' F (sep_swap' hDxu.1 hs) (by rw [← heq]; exact hDxu.2.1)
  · have hDxv := (hB2 Dxu).2 hDxu
    exact ⟨le_of_eq ((second_val F hDxv).symm.trans (second_val F hDxu)),
      (hB1.trans hlam2uv).le, Or.inr fun D hD => (hB2 D).2 hD⟩

private theorem core2 {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    (hF : IsSymmetricCutFunction F) (hS : SecondMincutsExist F) {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (h₁ : lam F u v = lam F x u) (h₂ : lam F x u = lam F x v)
    (C : Finset V) (hC : IsSecondMincut F u v C) (hside : x ∈ C ↔ u ∈ C) :
    lam2 F x v ≤ lam2 F x u ∧ lam2 F x v ≤ lam2 F u v ∧
      (IsSecondMincut F x v C ∨ ∀ D, IsSecondMincut F x u D → IsSecondMincut F x v D) := by
  obtain ⟨Dxu, hDxu⟩ := exists_second_of F hS hxu
  rcases second_mincut_type2 F hF u v x hxu hxv h₁ h₂ C hC hside with
    ⟨⟨hA1, hA2⟩, -⟩ | ⟨⟨hB1, hB2⟩, -⟩
  · refine ⟨?_, le_of_eq hA1, Or.inl hA2⟩
    rw [← second_val F hDxu]
    by_cases hs : Separates Dxu u v
    · rw [hA1]; exact lam2_le' F hs (by rw [h₁]; exact hDxu.2.1)
    · exact lam2_le' F (sep_swap' hDxu.1 hs) (by rw [← h₂]; exact hDxu.2.1)
  · have hDxv := (hB2 Dxu).2 hDxu
    exact ⟨le_of_eq ((second_val F hDxv).symm.trans (second_val F hDxu)),
      hB1.le, Or.inr fun D hD => (hB2 D).2 hD⟩

private theorem bval_eq {n : ℕ} (mem : ℕ → ℤ) (p : ℕ) (x u v : Fin n) :
    bval mem p x u v = if (x ∈ cutAt n mem p ↔ u ∈ cutAt n mem p) then ((v : ℕ) : ℤ)
      else ((u : ℕ) : ℤ) := by
  unfold bval
  simp only [mem_cutAt]
  congr 1
  exact propext ⟨fun h => not_iff_not.2 h, fun h => not_iff_not.1 h⟩

theorem solution :
    ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ), IsSymmetricCutFunction F →
      SecondMincutsExist F →
      ∀ (P : Oracle ℝ n) (σ : Store ℝ) (u v x : Fin n) (p₁ p₂ ruv rxu dest : ℕ),
        IsReady n σ → p₁ + n ≤ wordBound n → p₂ + n ≤ wordBound n →
        ruv ≤ wordBound n → rxu ≤ wordBound n → dest ≤ wordBound n →
        IsMincut F u v (cutAt n σ.mem p₁) → IsSecondMincut F u v (cutAt n σ.mem p₂) →
        σ.rmem ruv = lam F u v → σ.rmem rxu = lam F x u →
        x ≠ u → x ≠ v → lam F x u ≤ lam F u v → lam F x u = lam F x v →
        ∃ o : Outcome ℝ,
          Halts (machine P) elim2Program 0
            [((x : ℕ) : ℤ), ((u : ℕ) : ℤ), ((v : ℕ) : ℤ), (p₁ : ℤ), (p₂ : ℤ), (ruv : ℤ),
              (rxu : ℤ), (dest : ℤ)] σ o ∧
          o.work ≤ c ∧ o.depth ≤ c ∧
          ∃ a b : Fin n, ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
            o.store.mem dest = ((a : ℕ) : ℤ) ∧
            (lam2 F x a ≤ lam2 F x b ∧ lam2 F x a ≤ lam2 F u v) ∧
            (lam F x u < lam F u v →
              IsSecondMincut F x a (cutAt n σ.mem p₁) ∨
                ∀ D, IsSecondMincut F x b D → IsSecondMincut F x a D) ∧
            (lam F u v = lam F x u →
              IsSecondMincut F x a (cutAt n σ.mem p₂) ∨
                ∀ D, IsSecondMincut F x b D → IsSecondMincut F x a D) := by
  refine ⟨3, ?_⟩
  intro n F hF hS P σ u v x p₁ p₂ ruv rxu dest hσ hp1 hp2 hr1 hr2 hd hC1 hC2 hruv hrxu hxu hxv hle heq
  obtain ⟨o, hH, hw, hdp, hm⟩ := prog_spec P σ hσ x u v p₁ p₂ ruv rxu dest x.isLt u.isLt v.isLt
    hp1 hp2 hr1 hr2 hd
  refine ⟨o, hH, hw, hdp, ?_⟩
  rw [hruv, hrxu] at hm
  by_cases ht : lam F u v ≤ lam F x u
  · -- Type 2: the test is made on the second mincut
    have h₁ : lam F u v = lam F x u := le_antisymm ht hle
    rw [if_pos ht, bval_eq] at hm
    by_cases hs : (x ∈ cutAt n σ.mem p₂ ↔ u ∈ cutAt n σ.mem p₂)
    · rw [if_pos hs] at hm
      obtain ⟨k1, k2, k3⟩ := core2 F hF hS hxu hxv h₁ heq _ hC2 hs
      exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, hm, ⟨k1, k2⟩, fun h => absurd h₁.symm (ne_of_lt h),
        fun _ => k3⟩
    · rw [if_neg hs] at hm
      have h₁' : lam F v u = lam F x v := by rw [lam_comm, h₁, heq]
      obtain ⟨k1, k2, k3⟩ := core2 F hF hS hxv hxu h₁' heq.symm _ (isSecond_swap hC2)
        (side_swap hC2.1 hs)
      exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, hm, ⟨k1, by rw [lam2_comm F u v]; exact k2⟩,
        fun h => absurd h₁.symm (ne_of_lt h), fun _ => k3⟩
  · -- Type 1: the test is made on the mincut
    have hlt : lam F x u < lam F u v := not_le.1 ht
    rw [if_neg ht, bval_eq] at hm
    by_cases hs : (x ∈ cutAt n σ.mem p₁ ↔ u ∈ cutAt n σ.mem p₁)
    · rw [if_pos hs] at hm
      obtain ⟨k1, k2, k3⟩ := core1 F hF hS hxu hxv hlt heq _ hC1 hs
      exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, hm, ⟨k1, k2⟩, fun _ => k3,
        fun h => absurd h (ne_of_gt hlt)⟩
    · rw [if_neg hs] at hm
      have hlt' : lam F x v < lam F v u := by rw [← heq, lam_comm F v u]; exact hlt
      obtain ⟨k1, k2, k3⟩ := core1 F hF hS hxv hxu hlt' heq.symm _ (isMincut_swap hC1)
        (side_swap hC1.1 hs)
      exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, hm, ⟨k1, by rw [lam2_comm F u v]; exact k2⟩, fun _ => k3,
        fun h => absurd h (ne_of_gt hlt)⟩
