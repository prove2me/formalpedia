-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T15:03:12.514905+00:00
-- url     : https://prove2.me/submissions/9cf60b47-a6c4-4777-b1cc-88fba9ecbdc0

import Definitions.hex_11.hex_28.Def_RelatedSchedFPTAS796_Main_Lattice
import Theorems.hex_3d.hex_a3.Thm_RelatedSchedFPTAS796_Main_lemma_6_6
import Theorems.hex_53.hex_87.Thm_RelatedSchedFPTAS796_Main_section_6_2_eq_4
import Theorems.hex_a8.hex_52.Thm_RelatedSchedFPTAS796_Main_lemma_6_7
import Theorems.hex_3b.hex_40.Thm_RelatedSchedFPTAS796_Main_lemma_6_10

set_option autoImplicit false


open RelatedSchedFPTAS796.Main Module
open scoped Pointwise BigOperators

private def realEmbedding {d : ℕ} : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun := toReal
  map_zero' := by ext; simp [toReal]
  map_add' x y := by ext; simp [toReal, Int.cast_add]

private theorem cast_vector_sum {d : ℕ} (b : Fin d → Fin d → ℤ) (q : Fin d → ℤ) :
    toReal (∑ i, q i • b i) = ∑ i, (q i : ℝ) • toReal (b i) := by
  ext j
  simp [toReal, Finset.sum_apply, Int.cast_sum, Pi.smul_apply, zsmul_eq_mul,
    smul_eq_mul, Int.cast_mul]

private theorem cast_nsmul {d : ℕ} (x : Fin d → ℤ) (m : ℕ) :
    toReal (m • x) = (m : ℝ) • toReal x := by
  ext j
  simp [toReal, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Int.cast_mul]

private theorem basis_selection {d : ℕ} (A : Finset (Fin d → ℤ))
    (hZ : (latticeGen (A : Set (Fin d → ℤ))).FiniteIndex) :
    ∃ b : Fin d → Fin d → ℤ,
      IsBarycentricSpanner (toReal '' (A : Set (Fin d → ℤ))) (fun i => toReal (b i)) := by
  classical
  let Z := latticeGen (A : Set (Fin d → ℤ))
  let _ : Z.FiniteIndex := hZ
  let W := Submodule.span ℝ (toReal '' (A : Set (Fin d → ℤ)))
  have there (x : Fin d → ℤ) (hx : x ∈ Z) : toReal x ∈ W := by
    have hsub : Z ≤ W.toAddSubgroup.comap realEmbedding := (AddSubgroup.closure_le _).mpr
      (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩)
    exact hsub hx
  have hW : W = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin d)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have h := there (Z.index • Pi.single j 1) (Z.nsmul_index_mem _)
    rw [cast_nsmul] at h
    have he : toReal (Pi.single j (1 : ℤ)) = Pi.single j 1 := by
      ext i
      by_cases hi : i = j <;> simp [toReal, hi, Pi.single_eq_of_ne]
    rw [he] at h
    have hidx : (Z.index : ℝ) ≠ 0 := by exact_mod_cast hZ.index_ne_zero
    simpa [Pi.basisFun_apply, smul_smul, inv_mul_cancel₀ hidx] using W.smul_mem (Z.index : ℝ)⁻¹ h
  have hf : (toReal '' (A : Set (Fin d → ℤ))).Finite := A.finite_toSet.image _
  obtain ⟨s, hss, hs, hli⟩ := exists_linearIndependent ℝ (toReal '' (A : Set (Fin d → ℤ)))
  have hsfin : s.Finite := hf.subset hss
  letI := hsfin.fintype
  have hdim : Fintype.card s = d := by
    rw [← Set.toFinset_card, ← finrank_span_set_eq_card hli, hs]
    change finrank ℝ W = d
    rw [hW, finrank_top, Module.finrank_fin_fun]
  let e : Fin d ≃ s := Fintype.equivOfCardEq (by simpa using hdim.symm)
  obtain ⟨b, hl⟩ := lemma_6_6 _ hf
    ⟨fun i => (e i).val, hli.comp e e.injective, fun i => hss (e i).property⟩
  choose z hz he using hl.2.1
  exact ⟨z, by rw [funext he]; exact hl⟩

private theorem det_box_bound {d : ℕ} (N : Fin d → ℝ) (hN : ∀ i, 0 < N i)
    (B : Fin d → Fin d → ℝ) (hB : ∀ j i, |B j i| ≤ N i) :
    |(Matrix.of B).det| ≤ (d : ℝ) ^ d * ∏ i, N i := by
  classical
  let C : Matrix (Fin d) (Fin d) ℝ := fun j i => B j i / N i
  have he : Matrix.of B = C * Matrix.diagonal N := by
    ext j i
    change B j i = (C * Matrix.diagonal N) j i
    rw [Matrix.mul_diagonal, show C j i = B j i / N i from rfl, div_mul_cancel₀ _ (hN i).ne']
  have hc (j i : Fin d) : |C j i| ≤ 1 := by
    dsimp [C]
    rw [abs_div, abs_of_pos (hN i), div_le_iff₀ (hN i), one_mul]
    exact hB j i
  have hd : |C.det| ≤ (d.factorial : ℝ) := by
    simpa using (Matrix.det_le (abv := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ)) hc)
  have hprod : 0 ≤ ∏ i, N i := Finset.prod_nonneg fun i _ => (hN i).le
  rw [he, Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_of_nonneg hprod]
  apply mul_le_mul_of_nonneg_right _ hprod
  exact hd.trans (by exact_mod_cast Nat.factorial_le_pow d)

private theorem ceil_twice (x : ℝ) (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  linarith

private theorem selected_sum {d : ℕ} (A : Set (Fin d → ℤ)) (b : Fin d → Fin d → ℤ)
    (hb : ∀ i, b i ∈ A) (a : Fin d → ℕ) :
    (∑ i, a i • b i) ∈ (∑ i, a i) • A := by
  classical
  have h (s : Finset (Fin d)) : (∑ i ∈ s, a i • b i) ∈ (∑ i ∈ s, a i) • A := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, add_nsmul]
      exact Set.mem_add.mpr ⟨_, Set.nsmul_mem_nsmul (hb i), _, ih, rfl⟩
  exact h Finset.univ


theorem solution {d : ℕ} (N : Fin d → ℕ) (hN : ∀ i, 0 < N i) (A : Finset (Fin d → ℤ))
    (hbox : ∀ a ∈ A, ∀ i, 0 ≤ a i ∧ a i ≤ N i) (h0 : (0 : Fin d → ℤ) ∈ A)
    (hZ : (latticeGen (A : Set (Fin d → ℤ))).FiniteIndex) (k : ℕ)
    (hk : 12 * 3 ^ d * d ^ (d + 2) * ∏ i, N i ≤ k * A.card) :
    ∃ s ∈ latticeGen (A : Set (Fin d → ℤ)), ∀ z : Fin d → ℤ, (∀ i, |z i| ≤ N i) →
      s + (fun i => z i * ((latticeGen (A : Set (Fin d → ℤ))).index : ℤ)) ∈
        k • (A : Set (Fin d → ℤ)) := by
  classical
  by_cases hd : d = 0
  · subst d
    have ha : (A : Set (Fin 0 → ℤ)) = {0} := by
      ext x
      rw [show x = 0 from Subsingleton.elim _ _]
      exact iff_of_true h0 (Set.mem_singleton 0)
    refine ⟨0, (latticeGen (A : Set (Fin 0 → ℤ))).zero_mem, ?_⟩
    intro z _
    have h : (0 : Fin 0 → ℤ) + (fun i => z i * ((latticeGen (A : Set (Fin 0 → ℤ))).index : ℤ)) = 0 :=
      Subsingleton.elim _ _
    rw [h, ha, Set.nsmul_singleton, nsmul_zero]
    exact Set.mem_singleton _
  let Z := latticeGen (A : Set (Fin d → ℤ))
  let _ : Z.FiniteIndex := hZ
  let SA : Set (Fin d → ℤ) := A
  have hAZ : SA ⊆ Z := AddSubgroup.subset_closure
  have h0S : 0 ∈ SA := h0
  obtain ⟨b, hB⟩ := basis_selection A hZ
  let B (i : Fin d) := toReal (b i)
  have hBli : LinearIndependent ℝ B := hB.1
  have hbi (i : Fin d) : b i ∈ SA := by
    obtain ⟨x, hx, he⟩ := hB.2.1 i
    have e : x = b i := by
      ext j
      have hh := congrFun he j
      change (x j : ℝ) = (b i j : ℝ) at hh
      exact_mod_cast hh
    exact e ▸ hx
  let Λ := latticeGen (Set.range b)
  have hΛZ : Λ ≤ Z := (AddSubgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hAZ (hbi i))
  have hbint : LinearIndependent ℤ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have hac : ∑ j, (a j : ℝ) • B j = 0 := by
      rw [← cast_vector_sum b a, ha]
      exact realEmbedding.map_zero
    exact_mod_cast (Fintype.linearIndependent_iff.mp hBli _ hac i)
  have hspan : Λ.toIntSubmodule = Submodule.span ℤ (Set.range b) :=
    AddSubgroup.toIntSubmodule_closure _
  let βZ : Basis (Fin d) ℤ Λ := (Basis.span hbint).map (LinearEquiv.ofEq _ _ hspan.symm)
  have heZ (i : Fin d) : ((βZ i : Λ) : Fin d → ℤ) = b i := by
    change ((Basis.span hbint i : Submodule.span ℤ (Set.range b)) : Fin d → ℤ) = b i
    exact Basis.coe_span_apply hbint i
  have hdet : (Λ.index : ℝ) = |(Matrix.of B).det| := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin d)) Λ βZ,
      Nat.cast_natAbs, Int.cast_abs]
    congr 1
    rw [Basis.det_apply]
    let M := (Pi.basisFun ℤ (Fin d)).toMatrix fun x => ((βZ x : Λ) : Fin d → ℤ)
    change (Int.castRingHom ℝ) M.det = _
    rw [RingHom.map_det]
    have hm : (Int.castRingHom ℝ).mapMatrix M = (Matrix.of B).transpose := by
      ext i j
      simp [M, Basis.toMatrix_apply, heZ, B, toReal, Pi.basisFun_repr]
    rw [hm, Matrix.det_transpose]
  have hdetpos : 0 < |(Matrix.of B).det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp
      ((Matrix.of B).isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp hBli)))
  have hΛpos : 0 < Λ.index := by
    exact_mod_cast (hdet ▸ hdetpos)
  let _ : Λ.FiniteIndex := ⟨hΛpos.ne'⟩
  let e : Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' B hBli (by simp [Module.finrank_fin_fun])
  have he (i : Fin d) : e i = B i := by simp [e, coe_basisOfLinearIndependentOfCardEqFinrank']
  let coord (x : Fin d → ℤ) (i : Fin d) : ℝ := e.repr (toReal x) i
  have coord_sum (a : Fin d → ℝ) (x : Fin d → ℤ) (hx : toReal x = ∑ i, a i • B i) :
      ∀ i, coord x i = a i := by
    intro i
    dsimp only [coord]
    rw [hx, map_sum]
    simp [← he, map_smul, Finsupp.single_apply, Finset.sum_ite_eq']
  have coord_lattice (x : Fin d → ℤ) (hx : x ∈ Λ) :
      ∃ a : Fin d → ℤ, (∑ i, a i • b i) = x ∧ ∀ i, coord x i = (a i : ℝ) := by
    let a (i : Fin d) := βZ.repr ⟨x, hx⟩ i
    have hx' : ∑ i, a i • b i = x := by
      have h := congrArg (fun y : Λ => Λ.subtype y) (βZ.sum_repr ⟨x, hx⟩)
      rw [map_sum] at h
      simpa only [a, map_zsmul, AddSubgroup.subtype_apply, heZ] using h
    exact ⟨a, hx', coord_sum _ x (by rw [← cast_vector_sum, hx'])⟩
  have coord_add (x y : Fin d → ℤ) (i : Fin d) : coord (x + y) i = coord x i + coord y i := by
    change e.repr (realEmbedding (x + y)) i = _
    rw [map_add, map_add]
    rfl
  have coord_sub (x y : Fin d → ℤ) (i : Fin d) : coord (x - y) i = coord x i - coord y i := by
    change e.repr (realEmbedding (x - y)) i = _
    rw [map_sub, map_sub]
    rfl
  have coord_one (x : Fin d → ℤ) (hx : x ∈ SA) (i : Fin d) : |coord x i| ≤ 1 := by
    obtain ⟨a, ha, hh⟩ := hB.2.2 (toReal x) ⟨x, hx, rfl⟩
    rw [coord_sum a x hh i]
    exact ha i
  have coord_many (m : ℕ) (x : Fin d → ℤ) (hx : x ∈ m • SA) (i : Fin d) :
      |coord x i| ≤ m := by
    induction m generalizing x with
    | zero =>
      simp only [zero_nsmul, Set.mem_zero] at hx
      subst x
      change |e.repr (realEmbedding 0) i| ≤ _
      simp
    | succ m ih =>
      rw [succ_nsmul] at hx
      obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_add.mp hx
      rw [coord_add p q i, Nat.cast_succ]
      exact (abs_add_le _ _).trans (add_le_add (ih p hp) (coord_one q hq i))
  let R := Λ.relIndex Z
  let Q := QuotientAddGroup.mk' Λ
  let X := modL Λ SA
  let M := Nat.card X
  have hRidx : R * Z.index = Λ.index := AddSubgroup.relIndex_mul_index hΛZ
  have hRpos : 0 < R := by by_contra! h; simp [show R = 0 by omega] at hRidx; omega
  have hZpos : 0 < Z.index := Nat.pos_of_ne_zero hZ.index_ne_zero
  have hMR : M ≤ R := by
    have hT : Nat.card (Z.map Q) = R := by rw [← AddSubgroup.relIndex_ker Z Q, QuotientAddGroup.ker_mk']
    have hs : X ⊆ (Z.map Q : Set ((Fin d → ℤ) ⧸ Λ)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact AddSubgroup.mem_map.mpr ⟨x, hAZ hx, rfl⟩
    exact (Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)).trans_eq hT
  have h0X : 0 ∈ X := ⟨0, h0S, map_zero Q⟩
  have hMpos : 0 < M := by
    let _ : Nonempty X := ⟨⟨0, h0X⟩⟩
    exact Nat.card_pos
  let L : ℝ := (d : ℝ) ^ d * ∏ i, (N i : ℝ)
  have hNM (i : Fin d) : (0 : ℝ) < N i := by exact_mod_cast hN i
  have hBM (i j : Fin d) : |B i j| ≤ (N j : ℝ) := by
    have h := hbox (b i) (hbi i) j
    change |(b i j : ℝ)| ≤ _
    rw [abs_of_nonneg (by exact_mod_cast h.1)]
    exact_mod_cast h.2
  have hLR : (R : ℝ) ≤ L := by
    have hLidx : (Λ.index : ℝ) ≤ L := hdet.symm ▸ det_box_bound _ hNM B hBM
    have hc : R ≤ Λ.index := by
      rw [← hRidx]
      exact Nat.le_mul_of_pos_right _ hZpos
    exact (Nat.cast_le.mpr hc).trans hLidx
  let k₁ := 2 * ⌈(R : ℝ) / M⌉₊
  let r := ⌈L / R⌉₊
  have hkr : (k₁ : ℝ) ≤ 4 * R / M := by
    have ht : (1 : ℝ) ≤ R / M := (le_div_iff₀ (by exact_mod_cast hMpos)).mpr
      (by rw [one_mul]; exact_mod_cast hMR)
    have h := ceil_twice _ ht
    dsimp [k₁]
    push_cast
    rw [mul_div_assoc]
    linarith only [h]
  have hrr : (r : ℝ) ≤ 2 * L / R := by
    exact (ceil_twice _ ((le_div_iff₀ (by exact_mod_cast hRpos)).mpr (by simpa using hLR))).trans_eq
      (by ring)
  have hgen (Γ : AddSubgroup (Fin d → ℤ)) (hΓ : Γ < Z) : 2 ≤ (modL Γ SA).encard := by
    have hex : ∃ u ∈ SA, u ∉ Γ := by
      by_contra! h
      exact (not_le_of_gt hΓ) ((AddSubgroup.closure_le _).mpr h)
    obtain ⟨u, hu, hg⟩ := hex
    have hne : (QuotientAddGroup.mk u : (Fin d → ℤ) ⧸ Γ) ≠ 0 := fun h =>
      hg ((QuotientAddGroup.eq_zero_iff u).mp h)
    have hsub : {(0 : (Fin d → ℤ) ⧸ Γ), QuotientAddGroup.mk u} ⊆ modL Γ SA := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | h
      · exact ⟨0, h0S, (QuotientAddGroup.mk' Γ).map_zero⟩
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact ⟨u, hu, rfl⟩
    simpa [Set.encard_pair, hne, Ne.symm hne] using Set.encard_mono hsub
  have cover : modL Λ (k₁ • SA) = modL Λ (Z : Set (Fin d → ℤ)) := by
    apply lemma_6_7 Z Λ hZ (by infer_instance) hΛZ SA hAZ k₁ h0X _ hgen
    have hidx : (Λ.index : ℚ) / Z.index = R := by
      apply (div_eq_iff (by exact_mod_cast hZpos.ne')).mpr
      exact_mod_cast hRidx.symm
    rw [hidx]
    change (R : ℚ) ≤ ((k₁ / 2 : ℕ) : ℚ) * M
    have hs : (R : ℝ) ≤ (⌈(R : ℝ) / M⌉₊ : ℝ) * M :=
      (div_le_iff₀ (by exact_mod_cast hMpos)).mp (Nat.le_ceil _)
    have hs' : R ≤ ⌈(R : ℝ) / M⌉₊ * M := by exact_mod_cast hs
    exact_mod_cast (show R ≤ k₁ / 2 * M by simpa [k₁] using hs')
  let F : ℝ := 3 ^ d
  have hFpos : 0 < F := by positivity
  have hAM : (A.card : ℝ) ≤ F * M := by
    have h := section_6_2_eq_4 A b hB
    have h' := (div_le_iff₀ hFpos).mp h
    linarith
  have hAM1 : d = 1 → (A.card : ℝ) ≤ 2 * M := by
    intro hdim
    let j : Fin d := ⟨0, by omega⟩
    have hjo (i : Fin d) : i = j := by apply Fin.ext; dsimp [j]; omega
    have hbnonneg : 0 ≤ b j j := (hbox (b j) (hbi j) j).1
    have hbpos : 0 < b j j := by
      by_contra! hh
      have heq : b j = 0 := by
        ext i
        rw [hjo i]
        exact le_antisymm hh hbnonneg
      have hneq := hBli.ne_zero j
      apply hneq
      change toReal (b j) = 0
      rw [heq]
      ext i
      simp [toReal]
    have hcoord (x : SA) : 0 ≤ coord x j ∧ coord x j ≤ 1 := by
      have h := coord_one x x.property j
      have p := congrFun (e.sum_repr (toReal x)) j
      simp only [Pi.smul_apply, Finset.sum_apply, ← he] at p
      have p' : coord x j * (b j j : ℝ) = (x.val j : ℝ) := by
        rw [Finset.sum_eq_single j] at p
        · simpa only [he, B, toReal, smul_eq_mul, coord] using p
        · intro i _ hi; exact False.elim (hi (hjo i))
        · simp
      have hx := (hbox x x.property j).1
      have hh : (0 : ℝ) < b j j := by exact_mod_cast hbpos
      refine ⟨?_, (abs_le.mp h).2⟩
      exact nonneg_of_mul_nonneg_left (p'.symm ▸ (show 0 ≤ (x.val j : ℝ) by exact_mod_cast hx)) hh
    let g (x : SA) : X × Bool := (⟨Q x, x, x.property, rfl⟩, decide (coord x j = 1))
    have hg : Function.Injective g := by
      intro x y hxy
      have hh : Q x.val = Q y.val := congrArg (fun p : X × Bool => p.1.val) hxy
      have hz : x.val - y.val ∈ Λ := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change Q (x.val - y.val) = 0
        rw [map_sub, hh, sub_self]
      obtain ⟨a, _, ha⟩ := coord_lattice _ hz
      have hdiff := ha j
      rw [coord_sub] at hdiff
      have hx := hcoord x
      have hy := hcoord y
      have hbool : decide (coord x j = 1) = decide (coord y j = 1) := congrArg Prod.snd hxy
      have haint : -1 ≤ a j ∧ a j ≤ 1 := by
        constructor
        · exact_mod_cast (show (-1 : ℝ) ≤ (a j : ℝ) from by linarith)
        · exact_mod_cast (show (a j : ℝ) ≤ 1 from by linarith)
      have hc : coord x j = coord y j := by
        rcases (show a j = -1 ∨ a j = 0 ∨ a j = 1 by omega) with h | h | h
        · rw [h] at hdiff
          have hx0 : coord x j = 0 := by norm_num at hdiff; linarith
          have hy1 : coord y j = 1 := by norm_num at hdiff; linarith
          simp [hx0, hy1] at hbool
        · rw [h] at hdiff
          norm_num at hdiff
          linarith
        · rw [h] at hdiff
          have hx1 : coord x j = 1 := by norm_num at hdiff; linarith
          have hy0 : coord y j = 0 := by norm_num at hdiff; linarith
          simp [hx1, hy0] at hbool
      apply Subtype.ext
      ext i
      have hfun : e.repr (toReal x) = e.repr (toReal y) := by
        ext q
        rw [hjo q]
        exact hc
      have hre := congrFun (e.repr.injective hfun) i
      change (x.val i : ℝ) = (y.val i : ℝ) at hre
      exact_mod_cast hre
    have hc := Nat.card_le_card_of_injective g hg
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool)] at hc
    have hn : Nat.card SA = A.card := by
      change Nat.card ↥A = _
      simp [Nat.card_eq_fintype_card]
    rw [hn] at hc
    exact_mod_cast (show A.card ≤ 2 * M by simpa [mul_comm, M] using hc)
  have hApos : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have cost : (2 * d + 1) * k₁ + 2 * d * r ≤ k := by
    have hMposR : 0 < (M : ℝ) := by exact_mod_cast hMpos
    have hRposR : 0 < (R : ℝ) := by exact_mod_cast hRpos
    have hkr' := (le_div_iff₀ hMposR).mp hkr
    have hrr' := (le_div_iff₀ hRposR).mp hrr
    have hMR' : (M : ℝ) ≤ R := by exact_mod_cast hMR
    have hcost (C : ℝ) (hC : 0 ≤ C) (hAC : (A.card : ℝ) ≤ C * M) :
        (((2 * d + 1) * k₁ + 2 * d * r : ℕ) : ℝ) * A.card ≤
          ((2 * (d : ℝ) + 1) * 4 * C + 4 * d * C) * L := by
      have hkB := mul_le_mul_of_nonneg_left hAC (show 0 ≤ (k₁ : ℝ) by positivity)
      have hrB := mul_le_mul_of_nonneg_left (hAC.trans (mul_le_mul_of_nonneg_left hMR' hC))
        (show 0 ≤ (r : ℝ) by positivity)
      have hkC := mul_le_mul_of_nonneg_left hkr' hC
      have hrC := mul_le_mul_of_nonneg_left hrr' hC
      have hCL : C * R ≤ C * L := mul_le_mul_of_nonneg_left hLR hC
      have hKb : (k₁ : ℝ) * A.card ≤ 4 * C * L := by linarith [hkB, hkC, hCL]
      have hRb : (r : ℝ) * A.card ≤ 2 * C * L := by linarith [hrB, hrC]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hKb (show 0 ≤ 2 * (d : ℝ) + 1 by positivity),
        mul_le_mul_of_nonneg_left hRb (show 0 ≤ 2 * (d : ℝ) by positivity)]
    have htarget : (((2 * d + 1) * k₁ + 2 * d * r : ℕ) : ℝ) * A.card ≤
        12 * 3 ^ d * (d : ℝ) ^ (d + 2) * ∏ i, (N i : ℝ) := by
      by_cases h : d = 1
      · have hh := hcost 2 (by norm_num) (hAM1 h)
        simp [L, h] at hh ⊢
        have hN0 : 0 ≤ ∏ i, (N i : ℝ) := by positivity
        nlinarith
      · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
        have hFbound : ((2 * (d : ℝ) + 1) * 4 * F + 4 * d * F) ≤
            12 * F * (d : ℝ) ^ 2 := by
          have hline : 12 * (d : ℝ) + 4 ≤ 12 * (d : ℝ) ^ 2 := by
            nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) - 2 by linarith) (show 0 ≤ (d : ℝ) by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hline hFpos.le]
        refine (hcost F hFpos.le hAM).trans ((mul_le_mul_of_nonneg_right hFbound (by positivity)).trans_eq ?_)
        dsimp [L, F]
        rw [pow_add]
        ring
    have hk' : (12 * 3 ^ d * d ^ (d + 2) * ∏ i, N i : ℕ) ≤ k * A.card := hk
    have hh : (12 * 3 ^ d * (d : ℝ) ^ (d + 2) * ∏ i, (N i : ℝ)) ≤ (k : ℝ) * A.card := by exact_mod_cast hk'
    exact_mod_cast (le_of_mul_le_mul_right (htarget.trans hh) hApos)
  let s := ∑ i, (k₁ + r) • b i
  have hs : s ∈ Z := Z.sum_mem (fun i _ => Z.nsmul_mem (hAZ (hbi i)) _)
  refine ⟨s, hs, ?_⟩
  intro z hz
  let x := Z.index • z
  have hxZ : x ∈ Z := Z.nsmul_index_mem z
  have hxsmall (i : Fin d) : |coord x i| ≤ r := by
    have hr0 := Nat.le_ceil (L / R)
    have hr' : L ≤ (r : ℝ) * R := (div_le_iff₀ (by exact_mod_cast hRpos)).mp hr0
    have hLpos : 0 < L := lt_of_lt_of_le (by exact_mod_cast hRpos) hLR
    have hrpos : 0 < (r : ℝ) := lt_of_lt_of_le (div_pos hLpos (by exact_mod_cast hRpos)) hr0
    have hxB (i : Fin d) :
        |((r : ℝ)⁻¹ • toReal x) i| ≤ (N i : ℝ) * |(Matrix.of B).det| / L := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
      rw [show toReal x = (Z.index : ℝ) • toReal z from cast_nsmul _ _, Pi.smul_apply, smul_eq_mul,
        abs_mul, abs_of_nonneg (by positivity), ← hdet]
      have hz' : |toReal z i| ≤ (N i : ℝ) := by
        change |(z i : ℝ)| ≤ _
        exact_mod_cast (hz i)
      have hi' : (Λ.index : ℝ) = R * Z.index := by exact_mod_cast hRidx.symm
      rw [hi']
      apply (le_div_iff₀ hLpos).mpr
      have hscale : (r : ℝ)⁻¹ * L ≤ R := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact (div_le_iff₀ hrpos).mpr (by simpa only [mul_comm] using hr')
      calc
        _ = ((r : ℝ)⁻¹ * L * Z.index) * |toReal z i| := by ring
        _ ≤ ((r : ℝ)⁻¹ * L) * (Z.index : ℝ) * N i :=
          mul_le_mul_of_nonneg_left hz' (by positivity)
        _ ≤ _ := by
          calc
            _ ≤ (R : ℝ) * Z.index * N i := by gcongr
            _ = _ := by ring
    obtain ⟨t, ht, hsum⟩ := lemma_6_10 (fun i => (N i : ℝ)) hNM B hBM hBli _ hxB
    have heq : toReal x = ∑ i, ((r : ℝ) * t i) • B i := by
      calc
        _ = (r : ℝ) • ((r : ℝ)⁻¹ • toReal x) := by rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
        _ = _ := by rw [hsum, Finset.smul_sum]; simp [smul_smul]
    rw [coord_sum _ x heq i, abs_mul, abs_of_pos hrpos]
    exact mul_le_of_le_one_right hrpos.le (ht i)
  let y := s + x
  have hyZ : y ∈ Z := Z.add_mem hs hxZ
  have hyQ : Q y ∈ modL Λ (Z : Set (Fin d → ℤ)) := ⟨y, hyZ, rfl⟩
  rw [← cover] at hyQ
  obtain ⟨v, hv, hvQ⟩ := hyQ
  have hdiff : y - v ∈ Λ := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change Q (y - v) = 0
    change Q v = Q y at hvQ
    rw [map_sub, hvQ, sub_self]
  obtain ⟨u, hu, hcoord⟩ := coord_lattice _ hdiff
  have hcenter (i : Fin d) : coord s i = (k₁ : ℝ) + r := by
    apply coord_sum (fun _ => (k₁ : ℝ) + r) s _ i
    show toReal (∑ i, (k₁ + r) • b i) = _
    rw [show toReal (∑ i, (k₁ + r) • b i) = ∑ i, toReal ((k₁ + r) • b i) from map_sum realEmbedding _ _]
    simp only [cast_nsmul, Nat.cast_add, B]
  have hu_bounds (i : Fin d) : 0 ≤ u i ∧ u i ≤ ((2 * (k₁ + r) : ℕ) : ℤ) := by
    have h := hcoord i
    rw [coord_sub y v i, show y = s + x from rfl, coord_add s x i, hcenter] at h
    have hx := abs_le.mp (hxsmall i)
    have hv := abs_le.mp (coord_many k₁ v hv i)
    exact_mod_cast (show (0 : ℝ) ≤ (u i : ℝ) ∧ (u i : ℝ) ≤ 2 * ((k₁ : ℝ) + r) from
      ⟨by linarith, by linarith⟩)
  let n (i : Fin d) := (u i).toNat
  have hn (i : Fin d) : (n i : ℤ) = u i := Int.toNat_of_nonneg (hu_bounds i).1
  have hnsum : ∑ i, n i ≤ 2 * d * (k₁ + r) := by
    calc
      _ ≤ ∑ _i : Fin d, 2 * (k₁ + r) :=
        Finset.sum_le_sum (fun i _ => by exact_mod_cast (hn i).symm ▸ (hu_bounds i).2)
      _ = _ := by simp; ring
  have hy' : y = v + ∑ i, n i • b i := by
    have heq : (∑ i, n i • b i) = y - v := by
      simpa only [← natCast_zsmul, hn] using hu
    rw [heq]
    abel
  have hmem : y ∈ (k₁ + ∑ i, n i) • SA := by
    rw [add_nsmul, hy']
    exact Set.mem_add.mpr ⟨v, hv, _, selected_sum SA b hbi n, rfl⟩
  have hbudget : k₁ + ∑ i, n i ≤ k := by linarith [hnsum, cost]
  have hx : x = fun i => z i * (Z.index : ℤ) := by
    ext i
    simp [x, Pi.smul_apply, nsmul_eq_mul, mul_comm]
  rw [← hx]
  exact Set.nsmul_subset_nsmul_right h0S hbudget hmem


