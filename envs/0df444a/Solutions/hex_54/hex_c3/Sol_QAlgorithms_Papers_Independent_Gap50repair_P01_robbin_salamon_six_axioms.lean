-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap50repair.P01.robbin_salamon_six_axioms
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:39:55.129916+00:00
-- url     : https://prove2.me/submissions/0cf89720-163b-4c88-81a3-a4f8a7ff8c78

import Theorems.hex_34.hex_db.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_symplectic_polar_topology
import Theorems.hex_d2.hex_94.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_complex_linearity_blocks
import Theorems.hex_20.hex_40.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_unitary_circle_special_unitary

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Topology unitInterval

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic canonicalJ)
open Filter Set

private abbrev RsFamily := ∀ n : ℕ, (ℝ → GroupedRealMatrix n) → ℚ

private theorem robbinSalamon_halfInteger : IsHalfIntegerFamily (fun _ p => robbinSalamon p) := by
  intro n _ p _
  let q := regularPathRepresentative false p
  exact ⟨crossingSignature false q 0 + 2 * interiorCrossingSum false q +
    crossingSignature false q 1, rfl⟩

private def matrixPath {n : ℕ} {a b : SymplecticSpace n} (p : Path a b) :
    ℝ → GroupedRealMatrix n := fun t => (p.extend t).val

private theorem matrixPath_isPath {n : ℕ} {a b : SymplecticSpace n} (p : Path a b) :
    IsPath (matrixPath p) 1 := by
  exact ⟨(continuous_subtype_val.comp p.extend.continuous).continuousOn, fun t _ => (p.extend t).2⟩

@[simp] private theorem matrixPath_zero {n : ℕ} {a b : SymplecticSpace n} (p : Path a b) :
    matrixPath p 0 = a.val := by
  simp [matrixPath]

@[simp] private theorem matrixPath_one {n : ℕ} {a b : SymplecticSpace n} (p : Path a b) :
    matrixPath p 1 = b.val := by
  simp [matrixPath]

private def asPath {n : ℕ} (p : ℝ → GroupedRealMatrix n) (hp : IsPath p 1) :
    Path (⟨p 0, hp.2 0 unitInterval.zero_mem⟩ : SymplecticSpace n) ⟨p 1, hp.2 1 unitInterval.one_mem⟩ where
  toFun t := ⟨p t, hp.2 t t.2⟩
  continuous_toFun := Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hp.1) _
  source' := rfl
  target' := rfl

private theorem matrixPath_asPath {n : ℕ} {p : ℝ → GroupedRealMatrix n} (hp : IsPath p 1) :
    Set.EqOn (matrixPath (asPath p hp)) p (Set.Icc 0 1) := by
  intro t ht
  rw [matrixPath, Path.extend_apply _ ht]
  rfl

private theorem eqOn_fixedHomotopic {n : ℕ} {p q : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (hpq : Set.EqOn p q (Set.Icc 0 1)) : FixedHomotopic p q 1 := by
  refine ⟨fun x => p x.2, hp.1.comp continuous_snd.continuousOn (fun _ h => h.2), ?_, ?_, ?_⟩
  · exact fun _ _ t ht => hp.2 t ht
  · exact fun t ht => ⟨rfl, hpq ht⟩
  · exact fun _ _ => ⟨rfl, rfl⟩

private theorem rsCore_congr {f : RsFamily} (hf : RsCore f) {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ → GroupedRealMatrix n} (hp : IsPath p 1) (hq : IsPath q 1)
    (hpq : Set.EqOn p q (Set.Icc 0 1)) : f n p = f n q :=
  hf.2.1 n hn p q hp hq (eqOn_fixedHomotopic hp hpq)

private theorem fixedHomotopic_matrixPath {n : ℕ} {a b : SymplecticSpace n}
    {p q : Path a b} (h : p.Homotopic q) : FixedHomotopic (matrixPath p) (matrixPath q) 1 := by
  rcases h with ⟨H⟩
  let clamp : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hcl : Continuous clamp := continuous_projIcc
  have hval (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp t = (⟨t, ht⟩ : I) :=
    Set.projIcc_of_mem _ ht
  have h0 : clamp 0 = 0 := hval 0 unitInterval.zero_mem
  have h1 : clamp 1 = 1 := hval 1 unitInterval.one_mem
  refine ⟨fun x => (H (clamp x.1, clamp x.2)).val, ?_, ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.comp (H.continuous.comp
      ((hcl.comp continuous_fst).prodMk (hcl.comp continuous_snd)))).continuousOn
  · exact fun s _ t _ => (H (clamp s, clamp t)).2
  · intro t ht
    dsimp only [Prod.fst, Prod.snd, matrixPath]
    rw [h0, h1, hval t ht, Path.extend_apply _ ht, Path.extend_apply _ ht]
    exact ⟨congrArg Subtype.val (H.toHomotopy.apply_zero ⟨t, ht⟩),
      congrArg Subtype.val (H.toHomotopy.apply_one ⟨t, ht⟩)⟩
  · intro s _
    simp [h0, h1]

private theorem matrixPath_trans {n : ℕ} {a b c : SymplecticSpace n} (p : Path a b)
    (q : Path b c) : matrixPath (p.trans q) = catenate (matrixPath p) (matrixPath q) := by
  funext t
  by_cases ht : t ≤ 1 / 2
  · simp only [matrixPath, catenate, if_pos ht, Path.extend_trans_of_le_half p q ht]
  · simp only [matrixPath, catenate, if_neg ht, Path.extend_trans_of_half_le p q (le_of_not_ge ht)]

private theorem rsCore_matrixPath_refl {f : RsFamily} (hf : RsCore f) {n : ℕ} (hn : 1 ≤ n)
    (a : SymplecticSpace n) : f n (matrixPath (Path.refl a)) = 0 := by
  apply hf.2.2.2 n hn _ (matrixPath_isPath _) (Module.finrank ℝ (crossingSpace false a.val))
  intro t ht
  rw [matrixPath, Path.extend_apply _ ht]
  rfl

private theorem rsCore_matrixPath_homotopic {f : RsFamily} (hf : RsCore f) {n : ℕ} (hn : 1 ≤ n)
    {a b : SymplecticSpace n} {p q : Path a b} (h : p.Homotopic q) :
    f n (matrixPath p) = f n (matrixPath q) :=
  hf.2.1 n hn _ _ (matrixPath_isPath _) (matrixPath_isPath _) (fixedHomotopic_matrixPath h)

private theorem rsCore_matrixPath_trans {f : RsFamily} (hf : RsCore f) {n : ℕ} (hn : 1 ≤ n)
    {a b c : SymplecticSpace n} (p : Path a b) (q : Path b c) :
    f n (matrixPath (p.trans q)) = f n (matrixPath p) + f n (matrixPath q) := by
  rw [matrixPath_trans]
  exact hf.2.2.1 n hn _ _ (matrixPath_isPath _) (matrixPath_isPath _) (by simp)

private theorem rsCore_matrixPath_symm {f : RsFamily} (hf : RsCore f) {n : ℕ} (hn : 1 ≤ n)
    {a b : SymplecticSpace n} (p : Path a b) : f n (matrixPath p.symm) = -f n (matrixPath p) := by
  have h := rsCore_matrixPath_homotopic hf hn (Path.Homotopic.trans_symm p)
  rw [rsCore_matrixPath_trans hf hn, rsCore_matrixPath_refl hf hn] at h
  linarith

private theorem rsCore_nonfixed_zero {f : RsFamily} (hf : RsCore f) {n : ℕ} (hn : 1 ≤ n)
    {a b : SymplecticSpace n} (p : Path a b) (h : ∀ t, ((p t).val - 1).det ≠ 0) :
    f n (matrixPath p) = 0 := by
  apply hf.2.2.2 n hn _ (matrixPath_isPath _) 0
  intro t ht
  rw [matrixPath, Path.extend_apply _ ht, crossingSpace, if_neg (by decide : ¬ false = true)]
  have hinj := Matrix.mulVec_injective_of_det_ne_zero (h ⟨t, ht⟩)
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]

private def loopValue {f : RsFamily} (hf : RsCore f) {n : ℕ} (hn : 1 ≤ n)
    (a : SymplecticSpace n) : FundamentalGroup (SymplecticSpace n) a →* Multiplicative ℚ where
  toFun := Quotient.lift (fun p => Multiplicative.ofAdd (f n (matrixPath p)))
    (fun _ _ h => congrArg Multiplicative.ofAdd (rsCore_matrixPath_homotopic hf hn h))
  map_one' := congrArg Multiplicative.ofAdd (rsCore_matrixPath_refl hf hn a)
  map_mul' := by
    intro p q
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      induction q using Path.Homotopic.Quotient.ind with
      | mk q =>
        rw [FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans]
        change Multiplicative.ofAdd (f n (matrixPath (q.trans p))) =
          Multiplicative.ofAdd (f n (matrixPath p) + f n (matrixPath q))
        exact congrArg Multiplicative.ofAdd ((rsCore_matrixPath_trans hf hn q p).trans (add_comm _ _))

private theorem rsCore_agree_of_loop_and_reference {f g : RsFamily} (hf : RsCore f) (hg : RsCore g)
    {n : ℕ} (hn : 1 ≤ n) {a b : SymplecticSpace n} (p q : Path a b)
    (hloops : loopValue hf hn a = loopValue hg hn a)
    (hq : f n (matrixPath q) = g n (matrixPath q)) :
    f n (matrixPath p) = g n (matrixPath p) := by
  have h := DFunLike.congr_fun hloops
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm)))
  change Multiplicative.ofAdd (f n (matrixPath (p.trans q.symm))) =
    Multiplicative.ofAdd (g n (matrixPath (p.trans q.symm))) at h
  have h' := congrArg Multiplicative.toAdd h
  change f n (matrixPath (p.trans q.symm)) = g n (matrixPath (p.trans q.symm)) at h'
  rw [rsCore_matrixPath_trans hf hn, rsCore_matrixPath_trans hg hn,
    rsCore_matrixPath_symm hf hn, rsCore_matrixPath_symm hg hn, hq] at h'
  exact add_right_cancel h'

private theorem fixedHomotopic_endpoints {n : ℕ} {p q : ℝ → GroupedRealMatrix n}
    (h : FixedHomotopic p q 1) : p 0 = q 0 ∧ p 1 = q 1 := by
  obtain ⟨H, _, _, hpq, hends⟩ := h
  exact ⟨(hends 1 unitInterval.one_mem).1.symm.trans (hpq 0 unitInterval.zero_mem).2,
    (hends 1 unitInterval.one_mem).2.symm.trans (hpq 1 unitInterval.one_mem).2⟩

private theorem fixedHomotopic_of_path_homotopic {n : ℕ}
    {p q : ℝ → GroupedRealMatrix n} (hp : IsPath p 1) (hq : IsPath q 1)
    (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h : (asPath p hp).Homotopic
      ((asPath q hq).cast (Subtype.ext h0) (Subtype.ext h1))) : FixedHomotopic p q 1 := by
  obtain ⟨H, hHc, hHs, hH01, hHends⟩ := fixedHomotopic_matrixPath h
  have hq' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      matrixPath (a := ⟨p 0, hp.2 0 unitInterval.zero_mem⟩)
        (b := ⟨p 1, hp.2 1 unitInterval.one_mem⟩)
        ((asPath q hq).cast (Subtype.ext h0) (Subtype.ext h1)) t = q t := by
    rw [matrixPath, Path.extend_apply _ ht]
    rfl
  refine ⟨H, hHc, hHs, ?_, ?_⟩
  · intro t ht
    exact ⟨(hH01 t ht).1.trans (matrixPath_asPath hp ht), (hH01 t ht).2.trans (hq' t ht)⟩
  · intro s hs
    exact ⟨(hHends s hs).1.trans (matrixPath_asPath hp unitInterval.zero_mem),
      (hHends s hs).2.trans (matrixPath_asPath hp unitInterval.one_mem)⟩

private theorem path_homotopic_of_fixedHomotopic {n : ℕ}
    {p q : ℝ → GroupedRealMatrix n} (hp : IsPath p 1) (hq : IsPath q 1)
    (h : FixedHomotopic p q 1) (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    (asPath p hp).Homotopic ((asPath q hq).cast (Subtype.ext h0) (Subtype.ext h1)) := by
  obtain ⟨H, hHc, hHs, hH01, hHends⟩ := h
  let arg : I × I → ℝ × ℝ := fun st => (st.1.val, st.2.val)
  have harg : Continuous arg :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hcont : Continuous (H ∘ arg) :=
    continuousOn_univ.mp
      (hHc.comp harg.continuousOn (fun st _ => ⟨st.1.2, st.2.2⟩))
  refine ⟨{
    toFun := fun st => ⟨H (arg st), hHs st.1 st.1.2 st.2 st.2.2⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t; exact Subtype.ext ((hH01 t t.2).1)
  · intro t; exact Subtype.ext ((hH01 t t.2).2)
  · rintro s t (rfl | rfl)
    · exact Subtype.ext (hHends s s.2).1
    · exact Subtype.ext (hHends s s.2).2

private theorem fixedHomotopic_symm {n : ℕ} {p q : ℝ → GroupedRealMatrix n}
    (h : FixedHomotopic p q 1) : FixedHomotopic q p 1 := by
  obtain ⟨H, hHc, hHs, hH01, hHends⟩ := h
  have hmem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 1 - s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  obtain ⟨h0, h1⟩ := fixedHomotopic_endpoints ⟨H, hHc, hHs, hH01, hHends⟩
  refine ⟨fun st => H (1 - st.1, st.2), ?_, ?_, ?_, ?_⟩
  · exact hHc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      (fun st hst => ⟨hmem st.1 hst.1, hst.2⟩)
  · exact fun s hs t ht => hHs (1 - s) (hmem s hs) t ht
  · intro t ht
    simp only [sub_zero, sub_self]
    exact ⟨(hH01 t ht).2, (hH01 t ht).1⟩
  · intro s hs
    exact ⟨(hHends (1 - s) (hmem s hs)).1.trans h0, (hHends (1 - s) (hmem s hs)).2.trans h1⟩

private theorem fixedHomotopic_trans {n : ℕ} {p q r : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (hq : IsPath q 1) (hr : IsPath r 1)
    (hpq : FixedHomotopic p q 1) (hqr : FixedHomotopic q r 1) : FixedHomotopic p r 1 := by
  obtain ⟨hpq0, hpq1⟩ := fixedHomotopic_endpoints hpq
  obtain ⟨hqr0, hqr1⟩ := fixedHomotopic_endpoints hqr
  apply fixedHomotopic_of_path_homotopic hp hr (hpq0.trans hqr0) (hpq1.trans hqr1)
  refine (path_homotopic_of_fixedHomotopic hp hq hpq hpq0 hpq1).trans ?_
  exact (path_homotopic_of_fixedHomotopic hq hr hqr hqr0 hqr1).pathCast
    (Subtype.ext hpq0) (Subtype.ext hpq1)

/-- The choice of a smooth regular representative has the same defining predicate
on each fixed-endpoint homotopy class. -/
private theorem robbinSalamon_homotopic_of_regular_exists {n : ℕ}
    {p q : ℝ → GroupedRealMatrix n} (hp : IsPath p 1) (hq : IsPath q 1)
    (hpq : FixedHomotopic p q 1) (hreg : ∃ r, IsRegular false r ∧ FixedHomotopic p r 1) :
    robbinSalamon p = robbinSalamon q := by
  have heq : (fun r => IsRegular false r ∧ FixedHomotopic p r 1) =
      (fun r => IsRegular false r ∧ FixedHomotopic q r 1) := by
    funext r
    apply propext
    constructor
    · exact fun ⟨hr, hpr⟩ => ⟨hr, fixedHomotopic_trans hq hp hr.1 (fixedHomotopic_symm hpq) hpr⟩
    · exact fun ⟨hr, hqr⟩ => ⟨hr, fixedHomotopic_trans hp hq hr.1 hpq hqr⟩
  have hreg' : ∃ r, IsRegular false r ∧ FixedHomotopic q r 1 := heq ▸ hreg
  classical
  let chooseOr (P : (ℝ → GroupedRealMatrix n) → Prop) :=
    if h : ∃ r, P r then Classical.choose h else p
  have hchoice := congrArg chooseOr heq
  dsimp only [chooseOr] at hchoice
  rw [dif_pos hreg, dif_pos hreg'] at hchoice
  unfold robbinSalamon regularPathRepresentative
  rw [dif_pos hreg, dif_pos hreg', hchoice]

private theorem mem_symplecticGroup {n : ℕ} {A : GroupedRealMatrix n} :
    A ∈ Matrix.symplecticGroup (Fin n) ℝ ↔ IsSymplectic A := SymplecticGroup.mem_iff'

private def conjMap {n : ℕ} : C(SymplecticSpace n × SymplecticSpace n, SymplecticSpace n) where
  toFun x := by
    let A : Matrix.symplecticGroup (Fin n) ℝ := ⟨x.1.val, mem_symplecticGroup.mpr x.1.property⟩
    let B : Matrix.symplecticGroup (Fin n) ℝ := ⟨x.2.val, mem_symplecticGroup.mpr x.2.property⟩
    exact ⟨(A * B * A⁻¹).val, mem_symplecticGroup.mp (A * B * A⁻¹).property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous fun x : SymplecticSpace n × SymplecticSpace n =>
      x.1.val * x.2.val * ((-canonicalJ n) * x.1.val.transpose * canonicalJ n)
    fun_prop

@[simp] private theorem conjMap_val {n : ℕ} (A B : SymplecticSpace n) :
    (conjMap (A, B)).val = A.val * B.val * (A.val)⁻¹ := by
  change A.val * B.val * ((-canonicalJ n) * A.val.transpose * canonicalJ n) = _
  rw [SymplecticGroup.inv_eq_symplectic_inv _ (mem_symplecticGroup.mpr A.property)]
  rfl

private theorem conjugate_crossingSpace_finrank {n : ℕ} (A B : SymplecticSpace n) :
    Module.finrank ℝ (crossingSpace false (conjMap (A, B)).val) =
      Module.finrank ℝ (crossingSpace false B.val) := by
  have hdet := SymplecticGroup.symplectic_det (mem_symplecticGroup.mpr A.property)
  let e := Matrix.toLinearEquiv' A.val (Matrix.invertibleOfIsUnitDet _ hdet)
  have he (v : Coord n → ℝ) : e v = A.val *ᵥ v := rfl
  have key (v : Coord n → ℝ) :
      v ∈ crossingSpace false B.val ↔ e v ∈ crossingSpace false (conjMap (A, B)).val := by
    have hinv := Matrix.nonsing_inv_mul A.val hdet
    have hprod : (A.val * B.val * A.val⁻¹ - 1) * A.val = A.val * (B.val - 1) := by
      simp only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_assoc, hinv]
    simp only [crossingSpace, Bool.false_eq_true, if_false, LinearMap.mem_ker,
      Matrix.toLin'_apply, he, conjMap_val, Matrix.mulVec_mulVec, hprod]
    rw [← Matrix.mulVec_mulVec, ← he, ← e.injective.eq_iff (a := (B.val - 1) *ᵥ v) (b := 0)]
    simp only [e.map_zero]
  have hmap : (crossingSpace false B.val).map (e : (Coord n → ℝ) →ₗ[ℝ] Coord n → ℝ) =
      crossingSpace false (conjMap (A, B)).val := by
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (key w).mp hw
    · intro hv
      obtain ⟨w, rfl⟩ := e.surjective v
      exact ⟨w, (key w).mpr hv, rfl⟩
  rw [← hmap, LinearEquiv.finrank_map_eq]

private theorem rsCore_conjMap {f : RsFamily} (hf : RsCore f) {n : ℕ} (hn : 1 ≤ n)
    {A B C D : SymplecticSpace n} (q : Path A B) (p : Path C D) :
    f n (matrixPath ((q.prod p).map conjMap.continuous)) =
      f n (matrixPath (((Path.refl A).prod p).map conjMap.continuous)) := by
  let L := (((Path.refl A).prod p).map conjMap.continuous)
  let R := ((q.prod (Path.refl D)).map conjMap.continuous)
  have hLR : ((q.prod p).map conjMap.continuous).Homotopic (L.trans R) := by
    have h := (Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans q).symm
      (Path.Homotopy.transRefl p).symm).map conjMap
    refine ⟨h.cast rfl ?_⟩
    dsimp only [L, R]
    rw [← Path.map_trans, Path.trans_prod_eq_prod_trans]
  rw [rsCore_matrixPath_homotopic hf hn hLR, rsCore_matrixPath_trans hf hn]
  have hzero : f n (matrixPath R) = 0 := by
    apply hf.2.2.2 n hn _ (matrixPath_isPath _) (Module.finrank ℝ (crossingSpace false D.val))
    intro t ht
    rw [matrixPath, Path.extend_apply _ ht]
    exact conjugate_crossingSpace_finrank (q ⟨t, ht⟩) D
  rw [hzero, add_zero]

private theorem rsCore_moving_conjugation {f : RsFamily} (hf : RsCore f) {n : ℕ} (hn : 1 ≤ n)
    {A B C D : SymplecticSpace n} (q : Path A B) (p : Path C D)
    (a : Path (⟨1, by simp [IsSymplectic]⟩ : SymplecticSpace n) A) :
    f n (matrixPath ((q.prod p).map conjMap.continuous)) = f n (matrixPath p) := by
  let P := (⟨1, by simp [IsSymplectic]⟩ : SymplecticSpace n)
  let K := (((Path.refl P).prod p).map conjMap.continuous)
  let L := (((Path.refl A).prod p).map conjMap.continuous)
  let R := ((a.prod (Path.refl D)).map conjMap.continuous)
  let S := ((a.prod (Path.refl C)).map conjMap.continuous)
  rw [rsCore_conjMap hf hn q p]
  have hk : f n (matrixPath K) = f n (matrixPath p) := by
    apply rsCore_congr hf hn (matrixPath_isPath _) (matrixPath_isPath _)
    intro t ht
    simp only [matrixPath, Path.extend_apply _ ht]
    change (conjMap (P, p ⟨t, ht⟩)).val = (p ⟨t, ht⟩).val
    simp [P]
  have hzero {x : SymplecticSpace n} :
      f n (matrixPath ((a.prod (Path.refl x)).map conjMap.continuous)) = 0 := by
    apply hf.2.2.2 n hn _ (matrixPath_isPath _) (Module.finrank ℝ (crossingSpace false x.val))
    intro t ht
    rw [matrixPath, Path.extend_apply _ ht]
    exact conjugate_crossingSpace_finrank (a ⟨t, ht⟩) x
  have h : (K.trans R).Homotopic (S.trans L) := by
    refine ⟨((Path.Homotopic.prodHomotopy
      ((Path.Homotopy.reflTrans a).trans (Path.Homotopy.transRefl a).symm)
      ((Path.Homotopy.transRefl p).trans (Path.Homotopy.reflTrans p).symm)).map conjMap).cast ?_ ?_⟩
    · dsimp only [K, R]
      rw [← Path.map_trans, Path.trans_prod_eq_prod_trans]
    · dsimp only [S, L]
      rw [← Path.map_trans, Path.trans_prod_eq_prod_trans]
  have hv := rsCore_matrixPath_homotopic hf hn h
  rw [rsCore_matrixPath_trans hf hn, rsCore_matrixPath_trans hf hn] at hv
  simpa only [R, S, hzero, add_zero, zero_add, hk] using hv.symm

/-- A symmetric matrix coordinate for symplectic matrices transverse to the cut B. -/
private def cayleyAt {n : ℕ} (B A : GroupedRealMatrix n) : GroupedRealMatrix n :=
  canonicalJ n * ((A + B) * (A - B)⁻¹)

private theorem cayleyAt_symmetric {n : ℕ} {A B : GroupedRealMatrix n}
    (hA : IsSymplectic A) (hB : IsSymplectic B) (hdet : (A - B).det ≠ 0) :
    (cayleyAt B A).transpose = cayleyAt B A := by
  let D := A - B
  let C := A + B
  let J := canonicalJ n
  have hJ : J.transpose = -J := Matrix.J_transpose _ _
  have hD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hDt : (D⁻¹).transpose * D.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hD
  have hA' : A.transpose * J * A = J := hA
  have hB' : B.transpose * J * B = J := hB
  have key : D.transpose * J * C = -(C.transpose * J * D) := by
    dsimp only [D, C]
    rw [Matrix.transpose_sub, Matrix.transpose_add]
    noncomm_ring [hA', hB']
  have h := congrArg (fun X => (D⁻¹).transpose * (X * D⁻¹)) key
  change (J * (C * D⁻¹)).transpose = J * (C * D⁻¹)
  simp only [Matrix.transpose_mul, hJ, mul_neg, mul_assoc]
  have hleft : (D⁻¹).transpose * (D.transpose * J * C * D⁻¹) = J * (C * D⁻¹) := by
    simp only [mul_assoc, ← mul_assoc (D⁻¹).transpose D.transpose, hDt, one_mul]
  have hright : (D⁻¹).transpose * (-(C.transpose * J * D) * D⁻¹) =
      -((D⁻¹).transpose * (C.transpose * J)) := by
    simp only [neg_mul, mul_neg, mul_assoc, hD, mul_one]
  exact hright.symm.trans (h.symm.trans hleft)

/-- Center at the reference Lagrangian, with the normalization from the crossing form. -/
private def crossingChart {n : ℕ} (B A : GroupedRealMatrix n) : GroupedRealMatrix n :=
  (-1 / 2 : ℝ) • (cayleyAt B A - cayleyAt B 1)

private theorem crossingChart_symmetric {n : ℕ} {A B : GroupedRealMatrix n}
    (hA : IsSymplectic A) (hB : IsSymplectic B)
    (hAB : (A - B).det ≠ 0) (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0) :
    (crossingChart B A).transpose = crossingChart B A := by
  have hI : IsSymplectic (1 : GroupedRealMatrix n) := by simp [IsSymplectic]
  simp [crossingChart, Matrix.transpose_sub, cayleyAt_symmetric hA hB hAB,
    cayleyAt_symmetric hI hB hIB]

private theorem cayleyAt_eq_add_inv {n : ℕ} {A B : GroupedRealMatrix n}
    (hAB : (A - B).det ≠ 0) :
    cayleyAt B A = canonicalJ n + 2 • (canonicalJ n * (B * (A - B)⁻¹)) := by
  have hab : A + B = (A - B) + (B + B) := by abel
  unfold cayleyAt
  rw [hab, add_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAB),
    add_mul, mul_add, mul_add, mul_one, two_nsmul]

private theorem crossingChart_factor {n : ℕ} {A B : GroupedRealMatrix n}
    (hAB : (A - B).det ≠ 0) (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0) :
    crossingChart B A =
      (canonicalJ n * B * (A - B)⁻¹) * (A - 1) * (1 - B)⁻¹ := by
  let D := A - B
  let E := (1 : GroupedRealMatrix n) - B
  let J := canonicalJ n
  have hD := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hAB)
  have hE := Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hIB)
  have hAE : A - 1 = D - E := by dsimp only [D, E]; abel
  rw [crossingChart, cayleyAt_eq_add_inv hAB, cayleyAt_eq_add_inv hIB, add_sub_add_left_eq_sub, hAE]
  change (-1 / 2 : ℝ) • (2 • (J * (B * D⁻¹)) - 2 • (J * (B * E⁻¹))) =
    (J * B * D⁻¹) * (D - E) * E⁻¹
  simp only [two_nsmul, mul_sub, sub_mul, mul_assoc, hE, mul_one,
    hD, smul_sub, smul_add]
  module

private theorem crossingChart_mulVec_zero_iff {n : ℕ} {A B : GroupedRealMatrix n}
    (hB : IsSymplectic B) (hAB : (A - B).det ≠ 0)
    (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0) (v : Coord n → ℝ) :
    crossingChart B A *ᵥ ((1 - B) *ᵥ v) = 0 ↔ v ∈ crossingSpace false A := by
  have hunitB := SymplecticGroup.symplectic_det (mem_symplecticGroup.mpr hB)
  have hunitD : IsUnit (A - B).det := isUnit_iff_ne_zero.mpr hAB
  have hunitL : IsUnit (canonicalJ n * B * (A - B)⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact ((Matrix.isUnit_det_J (Fin n) ℝ).mul hunitB).mul (Matrix.isUnit_nonsing_inv_det _ hunitD)
  have hinj := Matrix.mulVec_injective_of_det_ne_zero (isUnit_iff_ne_zero.mp hunitL)
  rw [crossingChart_factor hAB hIB, Matrix.mulVec_mulVec, mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hIB), mul_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_zero (canonicalJ n * B * (A - B)⁻¹), hinj.eq_iff]
  rfl

private theorem omegaR_dot {n : ℕ} (v w : Coord n → ℝ) :
    omegaR v w = -(v ⬝ᵥ canonicalJ n *ᵥ w) := by
  change omegaR v w = -(v ⬝ᵥ Matrix.J (Fin n) ℝ *ᵥ w)
  rw [Matrix.J, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, zero_add, add_zero]
  conv_rhs => rw [show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) from by
    funext i; cases i <;> rfl]
  rw [sumElim_dotProduct_sumElim, dotProduct_neg, omegaR, Finset.sum_sub_distrib]
  abel

private theorem crossingSpace_iff_fixed {n : ℕ} {A : GroupedRealMatrix n} {v : Coord n → ℝ} :
    v ∈ crossingSpace false A ↔ A *ᵥ v = v := by
  simp only [crossingSpace, Bool.false_eq_true, if_false, LinearMap.mem_ker,
    Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

private theorem hasDerivWithinAt_crossingChart {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    {t : ℝ} {s : Set ℝ} {V B : GroupedRealMatrix n} (hp : HasDerivWithinAt p V s t)
    (hAB : (p t - B).det ≠ 0) :
    HasDerivWithinAt (fun x => crossingChart B (p x))
      (canonicalJ n * B * (p t - B)⁻¹ * V * (p t - B)⁻¹) s t := by
  let J := canonicalJ n
  let D := p t - B
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hAB)
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) hD.unit
  have hI : (↑hD.unit : GroupedRealMatrix n) = D := hD.unit_spec
  have hInv : (↑(hD.unit⁻¹) : GroupedRealMatrix n) = D⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (Ring.inverse_unit hD.unit).symm.trans (congrArg Ring.inverse hI)
  rw [hInv, hI] at hi
  have hd : HasDerivWithinAt (fun x => p x - B) V s t := hp.sub_const B
  have hd' : HasDerivWithinAt (fun x => (p x - B)⁻¹) (-(D⁻¹ * V * D⁻¹)) s t := by
    have hi' := hi.comp_hasDerivWithinAt t hd
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply] at hi'
    have hfun : (fun x => (p x - B)⁻¹) = Ring.inverse ∘ fun x => p x - B := by
      funext x
      exact Matrix.nonsing_inv_eq_ringInverse _
    erw [hfun]
    exact hi'
  have hr := (((hd'.const_mul B).const_mul J).const_smul (2 : ℝ)).const_add J
  have hs := (hr.sub_const (cayleyAt B 1)).const_smul (-1 / 2 : ℝ)
  have hc : ContinuousWithinAt (fun x => (p x - B).det) s t :=
    continuous_id.matrix_det.continuousAt.comp_continuousWithinAt hd.continuousWithinAt
  have hnear : ∀ᶠ x in nhdsWithin t s, (p x - B).det ≠ 0 := hc.eventually_ne hAB
  have heq (x : ℝ) (hx : (p x - B).det ≠ 0) :
      crossingChart B (p x) = (-1 / 2 : ℝ) •
        (J + (2 : ℝ) • (J * (B * (p x - B)⁻¹)) - cayleyAt B 1) := by
    rw [crossingChart, cayleyAt_eq_add_inv hx, two_nsmul, two_smul]
  have hs' := hs.congr_of_eventuallyEq (hnear.mono heq) (heq t hAB)
  convert hs' using 1 <;> try rfl
  simp only [mul_neg, smul_neg, D, J, mul_assoc, smul_smul]
  norm_num

/-- In the symmetric chart the derivative on the kernel is the pinned crossing form.
The change of coordinates on that kernel is multiplication by `1 - B`. -/
private theorem crossingChart_derivative_form {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hp : IsPath p 1)
    (hpd : DifferentiableWithinAt ℝ p (Set.Icc 0 1) t) {B : GroupedRealMatrix n}
    (hB : IsSymplectic B) (hAB : (p t - B).det ≠ 0)
    {v w : Coord n → ℝ} (hv : v ∈ crossingSpace false (p t))
    (hw : w ∈ crossingSpace false (p t)) :
    ((1 - B) *ᵥ v) ⬝ᵥ
      (derivWithin (fun x => crossingChart B (p x)) (Set.Icc 0 1) t) *ᵥ
        ((1 - B) *ᵥ w) = crossingBilinear p t v w := by
  let A := p t
  let D := A - B
  let J := canonicalJ n
  let V := pathDerivative p t
  have hp' : HasDerivWithinAt p V (Set.Icc 0 1) t := hpd.hasDerivWithinAt
  have hder := (hasDerivWithinAt_crossingChart hp' hAB).derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  erw [hder]
  change ((1 - B) *ᵥ v) ⬝ᵥ (J * B * D⁻¹ * V * D⁻¹) *ᵥ ((1 - B) *ᵥ w) =
    omegaR (A *ᵥ v) (V *ᵥ w)
  have he (x : Coord n → ℝ) (hx : x ∈ crossingSpace false A) :
      (1 - B) *ᵥ x = D *ᵥ x := by
    simp only [D, Matrix.sub_mulVec, Matrix.one_mulVec, crossingSpace_iff_fixed.mp hx]
  have hD := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hAB)
  have ha' : A.transpose * J * A = J := hp.2 t ht
  have hb' : B.transpose * J * B = J := hB
  have hkey : D.transpose * J * B = -(A.transpose * J * D) := by
    dsimp only [D]
    rw [Matrix.transpose_sub]
    noncomm_ring [ha', hb']
  rw [he v hv, he w hw, Matrix.mulVec_mulVec, mul_assoc _ D⁻¹ D, hD, mul_one,
    ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hcancel : D.transpose * (J * B * D⁻¹ * V) = -(A.transpose * J * V) := by
    rw [← mul_assoc D.transpose, ← mul_assoc D.transpose, ← mul_assoc D.transpose, hkey,
      neg_mul, neg_mul, mul_assoc (A.transpose * J), Matrix.mul_nonsing_inv D
        (isUnit_iff_ne_zero.mpr hAB), mul_one]
  rw [hcancel, ← Matrix.dotProduct_mulVec, Matrix.neg_mulVec, dotProduct_neg, omegaR_dot]
  congr 1
  change v ⬝ᵥ (A.transpose * J * V) *ᵥ w = (A *ᵥ v) ⬝ᵥ J *ᵥ (V *ᵥ w)
  rw [← Matrix.vecMul_transpose A, Matrix.dotProduct_mulVec _ J,
    Matrix.vecMul_vecMul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

private theorem crossingSpace_ne_bot_iff {n : ℕ} {A : GroupedRealMatrix n} :
    crossingSpace false A ≠ ⊥ ↔ (A - 1).det = 0 := by
  classical
  change (Matrix.toLin' (A - 1)).ker ≠ ⊥ ↔ (A - 1).det = 0
  rw [← LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.det_toLin']

/-- A regular zero of a matrix curve is isolated. A hypothetical sequence of unit
right null vectors limits to a unit vector in the central right kernel. Pairing
secants against the central left kernel contradicts nondegeneracy. -/
private theorem matrix_crossing_isolated {d : Type*} [Fintype d] [DecidableEq d]
    {Q : ℝ → Matrix d d ℝ} {D : Matrix d d ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Q D s t)
    (hreg : ∀ v : d → ℝ, Q t *ᵥ v = 0 →
      (∀ w : d → ℝ, w ᵥ* Q t = 0 → w ⬝ᵥ D *ᵥ v = 0) → v = 0) :
    ∀ᶠ x in 𝓝[s \ {t}] t, (Q x).det ≠ 0 := by
  classical
  by_contra! hnot
  let bad := {x ∈ s \ {t} | (Q x).det = 0}
  have hbad : t ∈ closure bad := by
    apply mem_closure_iff_nhdsWithin_neBot.mpr
    rw [show bad = s \ {t} ∩ {x | (Q x).det = 0} from rfl, nhdsWithin_inter']
    exact frequently_iff_neBot.mp hnot
  obtain ⟨xs, hxs, hx⟩ := mem_closure_iff_seq_limit.mp hbad
  have hx' : Tendsto xs atTop (𝓝[s \ {t}] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, Eventually.of_forall fun i => (hxs i).1⟩
  have hsing (i : ℕ) : ∃ v : d → ℝ, Q (xs i) *ᵥ v = 0 ∧ ‖v‖ = 1 := by
    have hn : (Matrix.toLin' (Q (xs i))).ker ≠ ⊥ := by
      rw [← LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.det_toLin']
      exact (hxs i).2
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hmul : Q (xs i) *ᵥ v = 0 := hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hmul, smul_zero]
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  choose vs hv hvnorm using hsing
  obtain ⟨v, hvs, φ, hφ, hlim⟩ := (isCompact_sphere (0 : d → ℝ) 1).tendsto_subseq
    (x := vs) (fun i => by simpa [Metric.mem_sphere, dist_zero_right] using hvnorm i)
  have hvnorm' : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hvs
  have hxφ := hx'.comp hφ.tendsto_atTop
  have hxφ' : Tendsto (xs ∘ φ) atTop (𝓝[s] t) := hxφ.mono_right (nhdsWithin_mono _ sdiff_subset)
  have hQφ := h.continuousWithinAt.tendsto.comp hxφ'
  have hm : Continuous (fun z : Matrix d d ℝ × (d → ℝ) => z.1 *ᵥ z.2) := by
    refine continuous_pi fun i => ?_
    change Continuous fun z : Matrix d d ℝ × (d → ℝ) => ∑ j, z.1 i j * z.2 j
    fun_prop
  have hker : Q t *ᵥ v = 0 := by
    apply tendsto_nhds_unique (hm.continuousAt.tendsto.comp (hQφ.prodMk_nhds hlim))
    simpa only [Function.comp_def, hv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : d → ℝ)) atTop (𝓝 0))
  have hpair (w : d → ℝ) (hw : w ᵥ* Q t = 0) : w ⬝ᵥ D *ᵥ v = 0 := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp h).comp hxφ
    have hcont : Continuous (fun z : Matrix d d ℝ × (d → ℝ) => w ⬝ᵥ z.1 *ᵥ z.2) := by
      change Continuous fun z : Matrix d d ℝ × (d → ℝ) =>
        ∑ i, w i * (∑ j, z.1 i j * z.2 j)
      fun_prop
    have hz (i : ℕ) : w ⬝ᵥ (slope Q t (xs (φ i))) *ᵥ vs (φ i) = 0 := by
      rw [slope_def_module, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec,
        hv, zero_sub, dotProduct_neg, Matrix.dotProduct_mulVec, hw,
        zero_dotProduct, neg_zero, smul_zero]
    apply tendsto_nhds_unique (hcont.continuousAt.tendsto.comp (hslope.prodMk_nhds hlim))
    simpa only [Function.comp_def, hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hv0 := hreg v hker hpair
  simp [hv0] at hvnorm'

private theorem fixed_leftKernel {n : ℕ} {A : GroupedRealMatrix n}
    (hA : IsSymplectic A) {w : Coord n → ℝ} (hw : A *ᵥ w = w) :
    (w ᵥ* canonicalJ n) ᵥ* (A - 1) = 0 := by
  have h := congrArg (fun M : GroupedRealMatrix n => w ᵥ* M) hA
  simp only [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, hw] at h
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, h, sub_self]

private theorem graph_crossing_isolated {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    {t : ℝ} {s : Set ℝ} {V : GroupedRealMatrix n} (hp : HasDerivWithinAt p V s t)
    (hA : IsSymplectic (p t))
    (hr : ∀ v : Coord n → ℝ, p t *ᵥ v = v →
      (∀ w : Coord n → ℝ, p t *ᵥ w = w → omegaR w (V *ᵥ v) = 0) → v = 0) :
    ∀ᶠ x in 𝓝[s \ {t}] t, (p x - 1).det ≠ 0 := by
  apply matrix_crossing_isolated (hp.sub_const 1)
  intro v hv hpair
  apply hr v (crossingSpace_iff_fixed.mp hv)
  intro w hw
  have hz := hpair (w ᵥ* canonicalJ n) (fixed_leftKernel hA hw)
  simp only [omegaR_dot, Matrix.dotProduct_mulVec, hz, neg_zero]

private theorem regular_crossing_isolated {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    (hp : IsRegular false p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ x in 𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t, (p x - 1).det ≠ 0 := by
  have hpd : DifferentiableWithinAt ℝ p (Set.Icc 0 1) t :=
    hp.2.1.differentiableOn (by norm_num) t ht
  apply graph_crossing_isolated (V := pathDerivative p t) hpd.hasDerivWithinAt (hp.1.2 t ht)
  intro v hv hpair
  apply hp.2.2 t ht v (crossingSpace_iff_fixed.mpr hv)
  intro w hw
  have hw' := crossingSpace_iff_fixed.mp hw
  rw [crossingBilinear, hv]
  have hsym : crossingBilinear p t v w = crossingBilinear p t w v := by
    let J := canonicalJ n
    let A := p t
    let V := pathDerivative p t
    let tr : GroupedRealMatrix n →L[ℝ] GroupedRealMatrix n :=
      (Matrix.transposeLinearEquiv (Coord n) (Coord n) ℝ ℝ).toLinearMap.toContinuousLinearMap
    have hd : HasDerivWithinAt p V (Set.Icc 0 1) t := hpd.hasDerivWithinAt
    have htr : HasDerivWithinAt (fun x => (p x).transpose) V.transpose (Set.Icc 0 1) t :=
      tr.hasFDerivAt.comp_hasDerivWithinAt t hd
    have ha := (htr.mul_const J).mul hd
    have ha0 : HasDerivWithinAt (fun x => (p x).transpose * J * p x) 0 (Set.Icc 0 1) t :=
      (hasDerivWithinAt_const t _ J).congr_of_mem (fun x hx => hp.1.2 x hx) ht
    have heq : V.transpose * J * A + A.transpose * J * V = 0 :=
      (ha.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm.trans
        (ha0.derivWithin (uniqueDiffOn_Icc_zero_one t ht))
    have htJ : J.transpose = -J := Matrix.J_transpose _ _
    have hsym' : (A.transpose * J * V).transpose = A.transpose * J * V := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, htJ, neg_mul, mul_neg, ← mul_assoc]
      exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans heq)
    simp only [crossingBilinear, omegaR_dot]
    congr 1
    change (A *ᵥ v) ⬝ᵥ J *ᵥ (V *ᵥ w) = (A *ᵥ w) ⬝ᵥ J *ᵥ (V *ᵥ v)
    simp only [← Matrix.vecMul_transpose A, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul]
    rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
    exact (congrArg (fun M : GroupedRealMatrix n => v ⬝ᵥ M *ᵥ w) hsym'.symm).trans
      (Matrix.dotProduct_transpose_mulVec (A.transpose * J * V) v w)
  have heq : omegaR v ((pathDerivative p t) *ᵥ w) = omegaR w ((pathDerivative p t) *ᵥ v) := by
    simpa only [crossingBilinear, hv, hw'] using hsym
  rw [heq]
  exact hpair w hw'

private theorem regular_crossings_finite {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    (hp : IsRegular false p) : (crossings false p).Finite := by
  let d := fun t => (p t - 1).det
  let S := {t ∈ Set.Icc (0 : ℝ) 1 | d t = 0}
  have hdc : ContinuousOn d (Set.Icc (0 : ℝ) 1) :=
    continuous_id.matrix_det.comp_continuousOn (hp.1.1.sub continuousOn_const)
  have hdc' : Continuous (Set.domRestrict (Set.Icc (0 : ℝ) 1) d) :=
    continuousOn_iff_continuous_domRestrict.mp hdc
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hS' : IsCompact {x : Set.Icc (0 : ℝ) 1 | d x = 0} :=
    (isClosed_singleton.preimage hdc').isCompact
  have hS : IsCompact S := by
    convert hS'.image continuous_subtype_val using 1
    ext x
    exact ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun ⟨x, hx, h⟩ => h ▸ ⟨x.2, hx⟩⟩
  have hdisc : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ht.1
    have hIso := regular_crossing_isolated hp ht'
    by_contra! hne
    have hle : 𝓝[≠] t ⊓ 𝓟 S ≤ 𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t := by
      rw [Set.sdiff_eq, inter_comm, nhdsWithin_inter']
      exact inf_le_inf_left _ (Filter.principal_mono.mpr fun _ h => h.1)
    have hmem : ∀ᶠ x in 𝓝[≠] t ⊓ 𝓟 S, x ∈ S := mem_inf_of_right (mem_principal_self S)
    have h0 : ∀ᶠ x in 𝓝[≠] t ⊓ 𝓟 S, d x = 0 := hmem.mono fun _ h => h.2
    obtain ⟨x, hx, hx'⟩ := (h0.and (hIso.filter_mono hle)).exists
    exact hx' hx
  apply (hS.finite hdisc).subset
  intro t ht
  exact ⟨Ioo_subset_Icc_self ht.1, crossingSpace_ne_bot_iff.mp ht.2⟩

section Inertia

open QuadraticMap QuadraticForm

private theorem positiveInertia_eq_sigPos {d : Type*} [Fintype d] [DecidableEq d]
    (W : Submodule ℝ (d → ℝ)) (Q : QuadraticForm ℝ (d → ℝ)) :
    positiveInertia W Q = sigPos (Q.restrict W) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨L, hLW, hdim, hpos⟩ := (Finset.mem_filter.mp hk).2
    let L' : Submodule ℝ W := L.comap W.subtype
    rw [← hdim, ← (Submodule.comapSubtypeEquivOfLe hLW).finrank_eq]
    apply (sigPos_isGreatest (Q.restrict W)).2
    refine ⟨L', rfl, ?_⟩
    intro u hu
    exact hpos u.val u.property (by simpa using hu)
  · obtain ⟨L, hL, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.restrict W)
    let L' : Submodule ℝ (d → ℝ) := L.map W.subtype
    have hdim : Module.finrank ℝ L' = Module.finrank ℝ L :=
      (Submodule.equivMapOfInjective W.subtype W.subtype_injective L).finrank_eq.symm
    have hb := L'.finrank_le
    rw [Module.finrank_pi_fintype, hdim, hL] at hb
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hb
    apply Finset.le_sup (f := id)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le hb, L', ?_, hdim.trans hL, ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      exact v.property
    · rintro _ ⟨v, hv, rfl⟩ hne
      exact hpos ⟨v, hv⟩ (by simpa using hne)

private def quadraticSignature {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M) : ℤ := (sigPos Q : ℤ) - sigNeg Q

private theorem formSignature_eq_quadraticSignature {d : Type*} [Fintype d] [DecidableEq d]
    (W : Submodule ℝ (d → ℝ)) (Q : QuadraticForm ℝ (d → ℝ)) :
    formSignature W Q = quadraticSignature (Q.restrict W) := by
  change (positiveInertia W Q : ℤ) - positiveInertia W (⇑(-Q)) = _
  rw [positiveInertia_eq_sigPos, positiveInertia_eq_sigPos]
  rfl

private theorem formSignature_bot {d : Type*} [Fintype d] [DecidableEq d]
    (q : (d → ℝ) → ℝ) : formSignature ⊥ q = 0 := by
  classical
  have hzero (f : (d → ℝ) → ℝ) : positiveInertia ⊥ f = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro k hk
    obtain ⟨L, hL, hr, _⟩ := (Finset.mem_filter.mp hk).2
    rw [eq_bot_iff.mpr hL, finrank_bot] at hr
    exact hr.ge
  simp [formSignature, hzero]

private theorem matrixSignature_eq {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℝ) :
    matrixSignature A = quadraticSignature A.toQuadraticForm' := by
  have heq (v : d → ℝ) : ∑ i, ∑ j, v i * A i j * v j = A.toQuadraticForm' v := by
    rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply']
    change (∑ i, ∑ j, v i * A i j * v j) = ∑ i, v i * ∑ j, A i j * v j
    simp only [Finset.mul_sum, mul_assoc]
  simp only [matrixSignature, heq, formSignature_eq_quadraticSignature]
  let e := Submodule.topEquiv (R := ℝ) (M := d → ℝ)
  have h : Equivalent (A.toQuadraticForm'.restrict ⊤) A.toQuadraticForm' :=
    ⟨{ toLinearEquiv := e, map_app' := fun _ => rfl }⟩
  unfold quadraticSignature
  rw [h.sigPos_eq, h.sigNeg_eq]

private theorem quadraticSignature_neg {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M) :
    quadraticSignature (-Q) = -quadraticSignature Q := by
  simp [quadraticSignature]

private theorem eventual_le_sigPos {X M : Type*} [TopologicalSpace X] [NormedAddCommGroup M]
    [NormedSpace ℝ M] [FiniteDimensional ℝ M] {Q : X → QuadraticForm ℝ M} {x : X}
    (hcont : Continuous fun z : X × M => Q z.1 z.2) :
    ∀ᶠ y in 𝓝 x, sigPos (Q x) ≤ sigPos (Q y) := by
  obtain ⟨V, hdim, hV⟩ := exists_finrank_eq_sigPos_and_posDef (Q x)
  have hpos : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : V) 1, 0 < Q y (v : M) := by
    apply (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hc : Continuous (fun z : X × V => Q z.1 (z.2 : M)) :=
      hcont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hv' : v ≠ 0 := by
      intro h
      simp [h] at hv
    exact hc.continuousAt.eventually (lt_mem_nhds (hV v hv'))
  filter_upwards [hpos] with y hy
  rw [← hdim]
  apply (sigPos_isGreatest (Q y)).2
  refine ⟨V, rfl, ?_⟩
  intro v hv
  let r : ℝ := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hunit : r • v ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have h := hy (r • v) hunit
  change 0 < Q y (r • (v : M)) at h
  rw [QuadraticMap.map_smul, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (mul_nonneg hr.le hr.le)

/-- Inertia is locally constant along each stratum of fixed nullity. -/
private theorem eventual_eq_inertia_of_radical_finrank {X M : Type*} [TopologicalSpace X]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {Q : X → QuadraticForm ℝ M} {x : X}
    (hcont : Continuous fun z : X × M => Q z.1 z.2) :
    ∀ᶠ y in 𝓝 x, Module.finrank ℝ (Q y).radical = Module.finrank ℝ (Q x).radical →
      sigPos (Q y) = sigPos (Q x) ∧ sigNeg (Q y) = sigNeg (Q x) := by
  have hp := eventual_le_sigPos (x := x) hcont
  have hn := eventual_le_sigPos (x := x) (Q := fun y => -Q y) hcont.neg
  filter_upwards [hp, hn] with y hpy hny hdim
  change sigNeg (Q x) ≤ sigNeg (Q y) at hny
  have hx := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q x)
  have hy := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q y)
  omega

private theorem continuous_quadraticMatrix {d : Type*} [Fintype d] [DecidableEq d] :
    Continuous (fun z : Matrix d d ℝ × (d → ℝ) => z.1.toQuadraticForm' z.2) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct]
  fun_prop

private theorem matrixQuadratic_radical {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.transpose = A) :
    A.toQuadraticForm'.radical = (Matrix.toLin' A).ker := by
  let B : LinearMap.BilinForm ℝ (d → ℝ) := Matrix.toBilin' A
  have hb (v w : d → ℝ) : B v w = v ⬝ᵥ A *ᵥ w := Matrix.toBilin'_apply' _ _ _
  have hsym (v w : d → ℝ) : B v w = B w v := by
    rw [hb, hb]
    exact (congrArg (fun M : Matrix d d ℝ => v ⬝ᵥ M *ᵥ w) hA.symm).trans
      (Matrix.dotProduct_transpose_mulVec A v w)
  have hassoc : A.toQuadraticForm'.associated = B :=
    QuadraticMap.associated_left_inverse _ hsym
  rw [QuadraticMap.radical_eq_ker_associated, hassoc]
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    ext i
    have hz := DFunLike.congr_fun hv (Pi.single i 1)
    simpa [hsym v, hb, single_dotProduct] using hz
  · intro hv
    apply LinearMap.ext
    intro w
    rw [hsym, hb]
    change A *ᵥ v = 0 at hv
    rw [hv, dotProduct_zero]
    rfl

end Inertia

private theorem jMatrix_eq (n : ℕ) : jMatrix n = canonicalJ n := by
  simp [jMatrix, omegaMatrix, canonicalJ, Matrix.fromBlocks_neg]

private theorem exponentialPath_symplectic {n : ℕ} {S : GroupedRealMatrix n}
    (hS : S.transpose = S) (t : ℝ) : IsSymplectic (exponentialPath S t) := by
  let J : GroupedRealMatrix n := canonicalJ n
  let K : GroupedRealMatrix n := t • (J * S)
  have hJt : J.transpose = -J := Matrix.J_transpose _ _
  have hJ2 : J * J = -1 := Matrix.J_squared _ _
  have hK : K.transpose * J = -(J * K) := by
    simp only [K, Matrix.transpose_smul, Matrix.transpose_mul, hS, hJt,
      mul_neg, smul_mul_assoc, mul_smul_comm, neg_mul, mul_assoc, hJ2,
      Matrix.mul_one, neg_neg, smul_neg]
    simp only [← mul_assoc J J S, hJ2, Matrix.neg_mul, Matrix.one_mul, smul_neg, neg_neg]
  have hcomm : SemiconjBy J K (-K.transpose) := by
    change J * K = -K.transpose * J
    rw [neg_mul, hK, neg_neg]
  unfold IsSymplectic
  rw [exponentialPath, jMatrix_eq, ← Matrix.exp_transpose]
  change NormedSpace.exp K.transpose * J * NormedSpace.exp K = J
  exact neg_neg K.transpose ▸ hcomm.exp_neg_mul_mul_exp_eq_self

private theorem exponentialPath_hasDerivAt {n : ℕ} (S : GroupedRealMatrix n) (t : ℝ) :
    HasDerivAt (exponentialPath S) (exponentialPath S t * (jMatrix n * S)) t :=
  hasDerivAt_exp_smul_const _ _

private theorem exponentialPath_isPath {n : ℕ} {S : GroupedRealMatrix n} (hS : S.transpose = S) :
    IsPath (exponentialPath S) 1 :=
  ⟨(continuous_iff_continuousAt.mpr fun t => (exponentialPath_hasDerivAt S t).continuousAt).continuousOn,
    fun t _ => exponentialPath_symplectic hS t⟩

private theorem exponentialPath_zero {n : ℕ} (S : GroupedRealMatrix n) : exponentialPath S 0 = 1 := by
  simp [exponentialPath]

private theorem exponentialPath_crossingForm {n : ℕ} {S : GroupedRealMatrix n}
    (hS : S.transpose = S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (v w : Coord n → ℝ) : crossingBilinear (exponentialPath S) t v w = v ⬝ᵥ S *ᵥ w := by
  let A := exponentialPath S t
  let J : GroupedRealMatrix n := canonicalJ n
  have hd : pathDerivative (exponentialPath S) t = A * (J * S) := by
    have h := (exponentialPath_hasDerivAt S t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
    calc
      pathDerivative (exponentialPath S) t = A * (jMatrix n * S) := h
      _ = A * (J * S) := congrArg (fun M : GroupedRealMatrix n => A * (M * S)) (jMatrix_eq n)
  have hA : A.transpose * J * A = J := exponentialPath_symplectic hS t
  have hJ : J * J = -1 := Matrix.J_squared _ _
  rw [crossingBilinear, hd, omegaR_dot, ← Matrix.vecMul_transpose A,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
  change -(v ⬝ᵥ (A.transpose * J) *ᵥ ((A * (J * S)) *ᵥ w)) = _
  rw [Matrix.mulVec_mulVec, ← mul_assoc, hA, ← mul_assoc, hJ, Matrix.neg_mul,
    Matrix.one_mul, Matrix.neg_mulVec, dotProduct_neg, neg_neg]

private theorem exponentialPath_regular_of_no_other_crossing {n : ℕ} {S : GroupedRealMatrix n}
    (hS : S.transpose = S) (hdet : S.det ≠ 0)
    (hno : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (exponentialPath S t - 1).det ≠ 0) :
    IsRegular false (exponentialPath S) := by
  refine ⟨exponentialPath_isPath hS, ?_, ?_⟩
  · apply AnalyticOnNhd.contDiffOn_of_completeSpace
    intro t _
    let K : GroupedRealMatrix n := jMatrix n * S
    have hsmul : AnalyticAt ℝ (fun x : ℝ => x • K) t := analyticAt_id.smul analyticAt_const
    have he : AnalyticAt ℝ (NormedSpace.exp : GroupedRealMatrix n → GroupedRealMatrix n) (t • K) :=
      NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ) (t • K)
        (by rw [Metric.mem_eball, NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
    exact AnalyticAt.comp (f := fun x : ℝ => x • K) he hsmul
  · intro t ht v hv hpair
    by_cases h : t = 0
    · subst t
      apply Matrix.mulVec_injective_of_det_ne_zero hdet
      rw [Matrix.mulVec_zero]
      apply dotProduct_self_eq_zero.mp
      rw [show S *ᵥ v ⬝ᵥ S *ᵥ v = v ⬝ᵥ S *ᵥ (S *ᵥ v) from
        (congrArg (fun A : GroupedRealMatrix n => (S *ᵥ v) ⬝ᵥ A *ᵥ v) hS.symm).trans
          (Matrix.dotProduct_transpose_mulVec S (S *ᵥ v) v)]
      rw [← exponentialPath_crossingForm hS ht]
      exact hpair _ (by simp [exponentialPath_zero, crossingSpace])
    · have hd : (exponentialPath S t - 1).det ≠ 0 := hno t ⟨lt_of_le_of_ne ht.1 (Ne.symm h), ht.2⟩
      have hker : crossingSpace false (exponentialPath S t) = ⊥ :=
        not_not.mp (mt crossingSpace_ne_bot_iff.mp hd)
      simpa only [hker, Submodule.mem_bot] using hv

private theorem exponentialPath_regularIndex_of_no_other_crossing {n : ℕ} {S : GroupedRealMatrix n}
    (hS : S.transpose = S)
    (hno : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (exponentialPath S t - 1).det ≠ 0) :
    regularIndex false (exponentialPath S) = (matrixSignature S : ℚ) / 2 := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := unitInterval.one_mem
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := unitInterval.zero_mem
  have h01 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hker : crossingSpace false (exponentialPath S 1) = ⊥ :=
    not_not.mp (mt crossingSpace_ne_bot_iff.mp (hno 1 h01))
  have hasEmpty : crossings false (exponentialPath S) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    exact hno t ⟨ht.1.1, ht.1.2.le⟩ (crossingSpace_ne_bot_iff.mp ht.2)
  have hsum : interiorCrossingSum false (exponentialPath S) = 0 := by
    unfold interiorCrossingSum
    split
    · rename_i hfin
      have hfin' : hfin.toFinset = ∅ := by simp [hasEmpty]
      simp [hfin']
    · rfl
  have hz : crossingSignature false (exponentialPath S) 0 = matrixSignature S := by
    have hform (v : Coord n → ℝ) : crossingBilinear (exponentialPath S) 0 v v =
        ∑ i, ∑ j, v i * S i j * v j := by
      rw [exponentialPath_crossingForm hS h0, ← Matrix.toBilin'_apply', Matrix.toBilin'_apply]
    simp only [crossingSignature, exponentialPath_zero, crossingSpace, Bool.false_eq_true, if_false,
      sub_self, map_zero, LinearMap.ker_zero, hform, matrixSignature]
  have hlast : crossingSignature false (exponentialPath S) 1 = 0 := by
    rw [crossingSignature, hker, formSignature_bot]
  simp [regularIndex, hz, hsum, hlast]

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)

private theorem continuous_complexify {n : ℕ} :
    Continuous (complexify : GroupedRealMatrix n → CMat n) := by
  apply continuous_matrix
  intro i j
  exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

private theorem complexify_exp {n : ℕ} (A : GroupedRealMatrix n) :
    complexify (NormedSpace.exp A) = NormedSpace.exp (complexify A) :=
  NormedSpace.map_exp (Complex.ofRealHom.mapMatrix) continuous_complexify A

private theorem complexify_smul {n : ℕ} (t : ℝ) (A : GroupedRealMatrix n) :
    complexify (t • A) = (t : ℂ) • complexify A := by
  ext i j
  simp [complexify, Matrix.smul_apply, smul_eq_mul]

private theorem complex_exp_mulVec_of_eigen {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} {v : d → ℂ} {z : ℂ} (hv : A *ᵥ v = z • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp z • v := by
  let L : Matrix d d ℂ →ₗ[ℂ] d → ℂ :=
    { toFun := fun A => A *ᵥ v
      map_add' := fun A B => Matrix.add_mulVec A B v
      map_smul' := fun c A => Matrix.smul_mulVec c A v }
  let Lc := L.toContinuousLinearMap
  have hpow (k : ℕ) : A ^ k *ᵥ v = z ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ']
      rw [mul_comm]
  change Lc (NormedSpace.exp A) = _
  simp only [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
  let Lv : ℂ →L[ℂ] (d → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
  change Lc (∑' (k : ℕ), (↑k.factorial : ℚ)⁻¹ • A ^ k) =
    Lv (∑' (k : ℕ), (↑k.factorial : ℚ)⁻¹ • z ^ k)
  have hA : Summable (fun k : ℕ => (↑k.factorial : ℚ)⁻¹ • A ^ k) :=
    by
      have h := NormedSpace.expSeries_summable' (𝕂 := ℂ) A
      simp only [inv_natCast_smul_eq ℂ ℚ] at h
      exact h
  have hz : Summable (fun k : ℕ => (↑k.factorial : ℚ)⁻¹ • z ^ k) :=
    by simpa only [inv_natCast_smul_eq ℂ ℚ] using NormedSpace.expSeries_summable' (𝕂 := ℂ) z
  erw [Lc.map_tsum hA, Lv.map_tsum hz]
  apply tsum_congr
  intro k
  change ((↑k.factorial : ℚ)⁻¹ • A ^ k) *ᵥ v = ((↑k.factorial : ℚ)⁻¹ • z ^ k) • v
  simp only [Matrix.smul_mulVec, hpow, smul_assoc]

/-- A fixed vector of a matrix exponential gives an eigenvalue of the
original matrix whose scalar exponential is one. -/
private theorem exists_eigen_of_exp_sub_one_det_zero {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : (NormedSpace.exp A - 1).det = 0) :
    ∃ z : ℂ, Complex.exp z = 1 ∧ ∃ v : d → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  let E : Matrix d d ℂ := NormedSpace.exp A
  let W := (Matrix.toLin' (E - 1)).ker
  have hker : W ≠ ⊥ := by
    change (Matrix.toLin' (E - 1)).ker ≠ ⊥
    rwa [← LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.det_toLin']
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hker
  have hcomm : Commute A E := (Commute.refl A).exp_right
  have hW (v : d → ℂ) : v ∈ W ↔ E *ᵥ v = v := by
    simp [W, Matrix.toLin'_apply, sub_eq_zero]
  have hinv (v : d → ℂ) (hv : v ∈ W) : (Matrix.toLin' A) v ∈ W := by
    rw [hW, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hcomm.eq.symm,
      ← Matrix.mulVec_mulVec, (hW v).mp hv]
  let f : Module.End ℂ W := (Matrix.toLin' A).restrict hinv
  obtain ⟨z, zEig⟩ := f.exists_eigenvalue
  obtain ⟨v, hv⟩ := zEig.exists_hasEigenvector
  have hv0 : v.val ≠ 0 := by
    intro hz
    exact hv.2 (Subtype.ext hz)
  have heig : A *ᵥ v.val = z • v.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1)
  have hscalar : Complex.exp z • v.val = (1 : ℂ) • v.val := by
    rw [← complex_exp_mulVec_of_eigen heig, one_smul, (hW v.val).mp v.property]
  obtain ⟨i, hi⟩ : ∃ i, v.val i ≠ 0 := by
    by_contra! h
    exact hv0 (funext h)
  refine ⟨z, ?_, v.val, hv0, heig⟩
  exact mul_right_cancel₀ hi (congrFun hscalar i)

private theorem complex_exp_ne_one_of_small {z : ℂ} (hz : z ≠ 0) (hsmall : ‖z‖ < 2 * Real.pi) :
    Complex.exp z ≠ 1 := by
  intro he
  obtain ⟨k, rfl⟩ := Complex.exp_eq_one_iff.mp he
  have hk : k ≠ 0 := by
    intro h; simp [h] at hz
  have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    have habs : |k| ≠ 0 := abs_ne_zero.mpr hk
    exact_mod_cast (show 1 ≤ |k| from Int.add_one_le_iff.mpr (lt_of_le_of_ne (abs_nonneg k) habs.symm))
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), ← Complex.ofReal_intCast,
    Complex.norm_real, Real.norm_eq_abs] at hsmall
  exact not_lt_of_ge (le_mul_of_one_le_left (by positivity) hk') hsmall

private theorem complexify_mul {n : ℕ} (A B : GroupedRealMatrix n) :
    complexify (A * B) = complexify A * complexify B :=
  (Complex.ofRealHom.mapMatrix).map_mul A B

private theorem complexify_sub_one {n : ℕ} (A : GroupedRealMatrix n) :
    complexify (A - 1) = complexify A - 1 := by
  change Complex.ofRealHom.mapMatrix (A - 1) = _
  rw [map_sub, map_one]
  rfl

private theorem complexify_det {n : ℕ} (A : GroupedRealMatrix n) :
    (complexify A).det = (A.det : ℂ) := (Complex.ofRealHom.map_det A).symm

open scoped Matrix.Norms.L2Operator in
private theorem smallSymmetric_mul_J_norm {n : ℕ} {S : GroupedRealMatrix n}
    (hS : IsSmallSymmetric S) : ‖complexify (jMatrix n * S)‖ < 2 * Real.pi := by
  let T : CMat n := complexify S
  let J : CMat n := complexify (jMatrix n)
  have hJt : (jMatrix n).transpose = -(jMatrix n) := by
    rw [jMatrix_eq]
    exact Matrix.J_transpose _ _
  have hJ2 : jMatrix n * jMatrix n = -1 := by
    rw [jMatrix_eq]
    exact Matrix.J_squared _ _
  have hJstar : star J = -J := by
    show J.conjTranspose = -J
    ext i j
    have h := congrFun (congrFun hJt i) j
    simpa [J, complexify, Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrArg (fun x : ℝ => (x : ℂ)) h
  have hJ2' : J * J = -1 := by
    change Complex.ofRealHom.mapMatrix (jMatrix n) * Complex.ofRealHom.mapMatrix (jMatrix n) = -1
    rw [← map_mul, hJ2, map_neg, map_one]
  have hJ : J ∈ unitary (CMat n) := by
    rw [Unitary.mem_iff, hJstar, neg_mul, mul_neg, hJ2', neg_neg]
    exact ⟨rfl, rfl⟩
  let U : unitary (CMat n) := ⟨J, hJ⟩
  have hT : T.IsHermitian := by
    ext i j
    have h := congrFun (congrFun hS.1 i) j
    simpa [T, complexify, Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrArg (fun x : ℝ => (x : ℂ)) h
  have heig (i : Coord n) : (hT.eigenvalues i : ℂ) ∈ eigenvalues S := by
    have hs : (hT.eigenvalues i : ℂ) ∈ spectrum ℂ T :=
      spectrum.algebraMap_mem ℂ (hT.eigenvalues_mem_spectrum_real i)
    have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hs
    unfold eigenvalues
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (complexify S).charpoly_monic.ne_zero]
    exact hr
  rw [complexify_mul]
  change ‖(U : CMat n) * T‖ < 2 * Real.pi
  rw [CStarRing.norm_coe_unitary_mul]
  have hnorm : ‖T‖ = ‖fun i => (hT.eigenvalues i : ℂ)‖ := by
    conv_lhs => rw [hT.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [hnorm]
  exact (pi_norm_lt_iff (x := fun i => (hT.eigenvalues i : ℂ)) (by positivity : 0 < 2 * Real.pi)).mpr (fun i => hS.2 _ (heig i))

open scoped Matrix.Norms.L2Operator in
private theorem exponentialPath_no_other_crossing {n : ℕ} (hn : 1 ≤ n)
    {S : GroupedRealMatrix n} (hS : IsSmallSymmetric S) (hdet : S.det ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : (exponentialPath S t - 1).det ≠ 0 := by
  let T := complexify (jMatrix n * S)
  let A : CMat n := (t : ℂ) • T
  intro hz
  have hAz : (NormedSpace.exp A - 1).det = 0 := by
    dsimp only [A, T]
    rw [← complexify_smul, ← complexify_exp, ← complexify_sub_one, complexify_det]
    exact_mod_cast hz
  obtain ⟨z, hexp, v, hv, heig⟩ := exists_eigen_of_exp_sub_one_det_zero A hAz
  have hAunit : A.det ≠ 0 := by
    rw [Matrix.det_smul, complexify_det, Matrix.det_mul, jMatrix_eq]
    have hJ := (Matrix.isUnit_det_J (Fin n) ℝ).ne_zero
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast ht.1.ne')) (by exact_mod_cast mul_ne_zero hJ hdet)
  have hz0 : z ≠ 0 := by
    rintro rfl
    have he : A *ᵥ v = A *ᵥ 0 := by simpa using heig
    exact hv (Matrix.mulVec_injective_of_det_ne_zero hAunit he)
  have hspec : z ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    rw [← LinearMap.det_toLin', LinearMap.det_eq_zero_iff_ker_ne_bot]
    refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.sub_mulVec, heig]
    ext i
    simp [Matrix.mulVec_diagonal, smul_eq_mul]
  have : NeZero n := ⟨by omega⟩
  have hzsmall : ‖z‖ < 2 * Real.pi := calc
    ‖z‖ ≤ ‖A‖ := spectrum.norm_le_norm_of_mem hspec
    _ = t * ‖T‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
      dsimp only [A]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    _ ≤ ‖T‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    _ < 2 * Real.pi := smallSymmetric_mul_J_norm hS
  exact complex_exp_ne_one_of_small hz0 hzsmall hexp

private theorem exponentialPath_regular_signature {n : ℕ} (hn : 1 ≤ n)
    {S : GroupedRealMatrix n} (hS : IsSmallSymmetric S) (hdet : S.det ≠ 0) :
    IsRegular false (exponentialPath S) ∧
      regularIndex false (exponentialPath S) = (matrixSignature S : ℚ) / 2 := by
  have hno (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) := exponentialPath_no_other_crossing hn hS hdet ht
  exact ⟨exponentialPath_regular_of_no_other_crossing hS.1 hdet hno,
    exponentialPath_regularIndex_of_no_other_crossing hS.1 hno⟩

/-- A small positive rotation of a given symplectic matrix removes fixed
vectors. The kernel pairing at time zero is the Euclidean inner product. -/
private theorem nonfixed_dense_near {n : ℕ} {A : GroupedRealMatrix n} (hA : IsSymplectic A) :
    A ∈ closure {B | IsSymplectic B ∧ (B - 1).det ≠ 0} := by
  let p : ℝ → GroupedRealMatrix n := fun t => A * exponentialPath 1 t
  have h1 : (1 : GroupedRealMatrix n).transpose = 1 := Matrix.transpose_one
  have hp0 : p 0 = A := by simp [p, exponentialPath_zero]
  have hps (t : ℝ) : IsSymplectic (p t) :=
    mem_symplecticGroup.mp (mul_mem (mem_symplecticGroup.mpr hA)
      (mem_symplecticGroup.mpr (exponentialPath_symplectic h1 t)))
  have hp' : HasDerivAt p (A * canonicalJ n) 0 := by
    have h := (exponentialPath_hasDerivAt (1 : GroupedRealMatrix n) 0).const_mul A
    have heq : A * (exponentialPath 1 0 * (jMatrix n * 1)) = A * canonicalJ n := by
      simp [exponentialPath_zero, jMatrix_eq]
    rwa [heq] at h
  have hIso := graph_crossing_isolated hp'.hasDerivWithinAt (s := Set.univ) (hps 0) ?_
  · have hC := hp'.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    rw [hp0] at hC
    apply mem_closure_of_tendsto hC
    filter_upwards [show ∀ᶠ t in 𝓝[≠] (0 : ℝ), (p t - 1).det ≠ 0 by simpa only [Set.sdiff_eq, Set.univ_inter] using hIso]
      with t ht
    exact ⟨hps t, ht⟩
  · intro v hv hpair
    have hz := hpair v hv
    have hJ : canonicalJ n * canonicalJ n = -(1 : GroupedRealMatrix n) := Matrix.J_squared _ _
    have hKv : (v ᵥ* canonicalJ n) ᵥ* A = v ᵥ* canonicalJ n := by
      have h := fixed_leftKernel (hp0 ▸ hps 0) hv
      rw [hp0, Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at h
      exact h
    rw [omegaR_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hKv, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hJ, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, neg_neg] at hz
    exact dotProduct_self_eq_zero.mp hz

private theorem exists_common_cut {n : ℕ} {A : GroupedRealMatrix n} (hA : IsSymplectic A) :
    ∃ B : GroupedRealMatrix n, IsSymplectic B ∧ (A - B).det ≠ 0 ∧ ((1 : GroupedRealMatrix n) - B).det ≠ 0 := by
  have h := nonfixed_dense_near (mem_symplecticGroup.mp (SymplecticGroup.neg_mem (mem_symplecticGroup.mpr hA)))
  have hdet : (A - (-A)).det ≠ 0 := by
    rw [sub_neg_eq_add, ← two_smul ℝ A, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (SymplecticGroup.symplectic_det (mem_symplecticGroup.mpr hA)).ne_zero
  have hc : Continuous (fun B : GroupedRealMatrix n => (A - B).det) :=
    (continuous_const.sub continuous_id).matrix_det
  have hn : {B : GroupedRealMatrix n | (A - B).det ≠ 0} ∈ 𝓝 (-A) :=
    hc.continuousAt.eventually_ne hdet
  obtain ⟨B, hB, hAB⟩ := mem_closure_iff_nhds.mp h _ hn
  have hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0 := by
    rw [← neg_sub, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hAB.2
  exact ⟨B, hAB.1, hB, hIB⟩

private theorem crossingChart_radical_finrank {n : ℕ} {A B : GroupedRealMatrix n}
    (hA : IsSymplectic A) (hB : IsSymplectic B) (hAB : (A - B).det ≠ 0)
    (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0) :
    Module.finrank ℝ ((crossingChart B A).toQuadraticForm').radical =
      Module.finrank ℝ (crossingSpace false A) := by
  let Q := crossingChart B A
  let E : GroupedRealMatrix n := 1 - B
  let e := Matrix.toLinearEquiv' E (Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hIB))
  rw [matrixQuadratic_radical (crossingChart_symmetric hA hB hAB hIB)]
  have hm : (crossingSpace false A).map (e : (Coord n → ℝ) →ₗ[ℝ] Coord n → ℝ) =
      (Matrix.toLin' Q).ker := by
    ext v
    rw [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (crossingChart_mulVec_zero_iff hB hAB hIB w).mpr hw
    · intro hv
      obtain ⟨w, rfl⟩ := e.surjective v
      exact ⟨w, (crossingChart_mulVec_zero_iff hB hAB hIB w).mp hv, rfl⟩
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem continuousOn_crossingChart {n : ℕ} (B : GroupedRealMatrix n) :
    ContinuousOn (crossingChart B) {A | (A - B).det ≠ 0} := by
  intro A hAB
  have hi : ContinuousAt (fun D : GroupedRealMatrix n => D⁻¹) (A - B) :=
    continuousAt_matrix_inv _ (by
      have h : (Ring.inverse : ℝ → ℝ) = (fun x : ℝ => x⁻¹) := funext Ring.inverse_eq_inv
      rw [h]
      exact continuousAt_inv₀ hAB)
  have hsub : Continuous (fun A : GroupedRealMatrix n => A - B) := continuous_id.sub continuous_const
  have hcomp : ContinuousAt (fun P : GroupedRealMatrix n => (P - B)⁻¹) A :=
    hi.comp (x := A) hsub.continuousAt
  have ha : ContinuousAt (fun P : GroupedRealMatrix n => P + B) A :=
    (continuous_id.add continuous_const).continuousAt
  have hj : ContinuousAt (fun _ : GroupedRealMatrix n => canonicalJ n) A := continuousAt_const
  have hq : ContinuousAt (fun P => cayleyAt B P) A := hj.mul (ha.mul hcomp)
  exact ((hq.sub continuousAt_const).const_smul (-1 / 2 : ℝ)).continuousWithinAt

private theorem isLocallyConstant_signature_on_stratum {n : ℕ} {A B : GroupedRealMatrix n}
    (hA : IsSymplectic A) (hB : IsSymplectic B) (hAB : (A - B).det ≠ 0)
    (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0) :
    ∀ᶠ P in 𝓝[{P | IsSymplectic P ∧ (P - B).det ≠ 0}] A,
      Module.finrank ℝ (crossingSpace false P) = Module.finrank ℝ (crossingSpace false A) →
        matrixSignature (crossingChart B P) = matrixSignature (crossingChart B A) := by
  let s : Set (GroupedRealMatrix n) := {P | IsSymplectic P ∧ (P - B).det ≠ 0}
  have hc : ContinuousWithinAt (crossingChart B) s A :=
    (continuousOn_crossingChart B A hAB).mono fun P h => h.2
  have h := hc (eventual_eq_inertia_of_radical_finrank
    (Q := fun P : GroupedRealMatrix n => P.toQuadraticForm')
    (x := crossingChart B A) continuous_quadraticMatrix)
  filter_upwards [h, self_mem_nhdsWithin (s := s)] with P hP hmem hdim
  have h' := hP ((crossingChart_radical_finrank hmem.1 hB hmem.2 hIB).trans
    (hdim.trans (crossingChart_radical_finrank hA hB hAB hIB).symm))
  simp only [matrixSignature_eq, quadraticSignature, h'.1, h'.2]

private def uncayleyAt {n : ℕ} (B Q : GroupedRealMatrix n) : GroupedRealMatrix n :=
  B + (Q - canonicalJ n)⁻¹ * ((2 : ℝ) • (canonicalJ n * B))

private theorem uncayleyAt_symplectic {n : ℕ} {B Q : GroupedRealMatrix n}
    (hB : IsSymplectic B) (hQ : Q.transpose = Q) (hdet : (Q - canonicalJ n).det ≠ 0) :
    IsSymplectic (uncayleyAt B Q) ∧ ((uncayleyAt B Q) - B).det ≠ 0 := by
  let J : GroupedRealMatrix n := canonicalJ n
  let K := Q - J
  let D := K⁻¹ * ((2 : ℝ) • (J * B))
  have hK := isUnit_iff_ne_zero.mpr hdet
  have hJt : J.transpose = -J := Matrix.J_transpose _ _
  have hB' : B.transpose * J * B = J := hB
  have hBdet := (SymplecticGroup.symplectic_det (mem_symplecticGroup.mpr hB)).ne_zero
  have hDunit : IsUnit D.det := by
    unfold D
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hK).mul
      (((isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).pow _).mul
        ((Matrix.isUnit_det_J (Fin n) ℝ).mul (isUnit_iff_ne_zero.mpr hBdet)))
  have hKD : K * D = (2 : ℝ) • (J * B) := by
    rw [show K * D = (K * K⁻¹) * ((2 : ℝ) • (J * B)) from (mul_assoc _ _ _).symm,
      Matrix.mul_nonsing_inv K hK, one_mul]
  have hQD : Q * D = J * D + (2 : ℝ) • (J * B) := by
    change (Q - J) * D = _ at hKD
    rwa [sub_mul, sub_eq_iff_eq_add, add_comm] at hKD
  have hDQD : D.transpose * Q * D = D.transpose * J * D + (2 : ℝ) • (D.transpose * J * B) := by
    rw [mul_assoc, hQD, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc (D.transpose) J B]
  have heq : -(D.transpose * J * D) - (2 : ℝ) • (B.transpose * J * D) =
      D.transpose * J * D + (2 : ℝ) • (D.transpose * J * B) := by
    conv_rhs => rw [← hDQD]
    have htr := congrArg Matrix.transpose hDQD
    rw [Matrix.transpose_add, Matrix.transpose_smul] at htr
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ, hJt, neg_mul, mul_neg] at htr
    simpa only [mul_assoc, sub_eq_add_neg, smul_neg] using htr.symm
  have hcross : D.transpose * J * D + B.transpose * J * D + D.transpose * J * B = 0 := by
    ext i j
    have h := congrFun (congrFun heq i) j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    change _ = (0 : ℝ)
    linarith only [h]
  constructor
  · change (B + D).transpose * J * (B + D) = J
    simp only [Matrix.transpose_add, add_mul, mul_add, hB']
    rw [show J + D.transpose * J * B + (B.transpose * J * D + D.transpose * J * D) =
      J + (D.transpose * J * D + B.transpose * J * D + D.transpose * J * B) by abel]
    rw [hcross, add_zero]
  · change ((B + D) - B).det ≠ 0
    rw [add_sub_cancel_left]
    exact isUnit_iff_ne_zero.mp hDunit

private theorem cayleyAt_uncayleyAt {n : ℕ} {B Q : GroupedRealMatrix n}
    (hB : IsSymplectic B) (hQ : Q.transpose = Q) (hdet : (Q - canonicalJ n).det ≠ 0) :
    cayleyAt B (uncayleyAt B Q) = Q := by
  let J : GroupedRealMatrix n := canonicalJ n
  let K := Q - J
  let D := K⁻¹ * ((2 : ℝ) • (J * B))
  have hK := isUnit_iff_ne_zero.mpr hdet
  have hd := (uncayleyAt_symplectic hB hQ hdet).2
  change ((B + D) - B).det ≠ 0 at hd
  rw [add_sub_cancel_left] at hd
  rw [cayleyAt_eq_add_inv (uncayleyAt_symplectic hB hQ hdet).2]
  change J + 2 • (J * (B * ((B + D) - B)⁻¹)) = Q
  rw [add_sub_cancel_left, two_nsmul, ← two_smul ℝ, ← mul_assoc, ← smul_mul_assoc]
  have hKD : K * D = (2 : ℝ) • (J * B) := by
    dsimp only [D]
    rw [← mul_assoc, Matrix.mul_nonsing_inv K hK, one_mul]
  rw [← hKD, mul_assoc, Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hd), mul_one]
  exact add_sub_cancel _ _

private theorem exists_cayleyAt_invertible {n : ℕ} {A B : GroupedRealMatrix n}
    (hB : IsSymplectic B) (hdet : (A - B).det ≠ 0) :
    (cayleyAt B A - canonicalJ n).det ≠ 0 := by
  rw [cayleyAt_eq_add_inv hdet, add_sub_cancel_left, two_nsmul, ← two_smul ℝ, Matrix.det_smul,
    Matrix.det_mul, Matrix.det_mul]
  have hBdet := (SymplecticGroup.symplectic_det (mem_symplecticGroup.mpr hB)).ne_zero
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (Matrix.isUnit_det_J (Fin n) ℝ).ne_zero
      (mul_ne_zero hBdet (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hdet)).ne_zero))

private theorem uncayleyAt_cayleyAt {n : ℕ} {A B : GroupedRealMatrix n}
    (hB : IsSymplectic B) (hdet : (A - B).det ≠ 0) :
    uncayleyAt B (cayleyAt B A) = A := by
  let D := A - B
  let K := cayleyAt B A - canonicalJ n
  have hK := isUnit_iff_ne_zero.mpr (exists_cayleyAt_invertible hB hdet)
  have hKD : K * D = (2 : ℝ) • (canonicalJ n * B) := by
    unfold K
    rw [cayleyAt_eq_add_inv hdet, add_sub_cancel_left, two_nsmul, ← two_smul ℝ, smul_mul_assoc, mul_assoc,
      mul_assoc B, Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hdet), mul_one]
  change B + K⁻¹ * ((2 : ℝ) • (canonicalJ n * B)) = A
  rw [← hKD, ← mul_assoc, Matrix.nonsing_inv_mul _ hK, one_mul]
  exact add_sub_cancel _ _

private theorem matrixSignature_constant_on_chart_path {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    {B : GroupedRealMatrix n} (hB : IsSymplectic B) (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0)
    (hp : IsPath p 1) (hcut : ∀ t ∈ Set.Icc (0 : ℝ) 1, (p t - B).det ≠ 0)
    (k : ℕ) (hk : ∀ t ∈ Set.Icc (0 : ℝ) 1, Module.finrank ℝ (crossingSpace false (p t)) = k) :
    matrixSignature (crossingChart B (p 0)) = matrixSignature (crossingChart B (p 1)) := by
  let sig : I → ℤ := fun t => matrixSignature (crossingChart B (p t))
  have hpc : Continuous (fun t : I => p t) := continuousOn_iff_continuous_domRestrict.mp hp.1
  have hloc : IsLocallyConstant sig := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have ht : t.val ∈ Set.Icc (0 : ℝ) 1 := t.property
    have h := isLocallyConstant_signature_on_stratum (hp.2 t ht) hB (hcut t ht) hIB
    have htend : Tendsto (fun t : I => p t) (𝓝 t)
        (𝓝[{P | IsSymplectic P ∧ (P - B).det ≠ 0}] (p t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hpc.continuousAt, Eventually.of_forall fun x => ⟨hp.2 x x.property, hcut x x.property⟩⟩
    filter_upwards [htend h] with t' h'
    exact h' ((hk t' t'.property).trans (hk t ht).symm)
  exact hloc.apply_eq_of_preconnectedSpace 0 1

section SignatureJump

open QuadraticMap QuadraticForm

private theorem quadraticSignature_equiv {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    {P : QuadraticForm ℝ M} {Q : QuadraticForm ℝ N} (e : P.Equivalent Q) :
    quadraticSignature P = quadraticSignature Q := by
  simp only [quadraticSignature, e.sigPos_eq, e.sigNeg_eq]

private theorem radical_prod {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : QuadraticForm ℝ M) (Q : QuadraticForm ℝ N) :
    (P.prod Q).radical = P.radical.prod Q.radical := by
  ext ⟨x, y⟩
  simp only [QuadraticMap.radical_eq_ker_associated, LinearMap.mem_ker, associated_prod,
    Submodule.mem_prod, LinearMap.ext_iff, LinearMap.zero_apply, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, LinearMap.fst_apply, LinearMap.snd_apply, Prod.forall]
  constructor
  · intro h
    exact ⟨fun u => by simpa using h u 0, fun v => by simpa using h 0 v⟩
  · rintro ⟨hx, hy⟩ u v
    simp [hx u, hy v]

private def submoduleProdEquiv {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (V : Submodule ℝ M) (W : Submodule ℝ N) :
    (V.prod W : Submodule ℝ (M × N)) ≃ₗ[ℝ] V × W where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun x := ⟨(x.1, x.2), ⟨x.1.property, x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem sigPos_prod_lower {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (P : QuadraticForm ℝ M) (Q : QuadraticForm ℝ N) :
    sigPos P + sigPos Q ≤ sigPos (P.prod Q) := by
  obtain ⟨V, hV, hp⟩ := exists_finrank_eq_sigPos_and_posDef P
  obtain ⟨W, hW, hq⟩ := exists_finrank_eq_sigPos_and_posDef Q
  let he := submoduleProdEquiv V W
  have hdim : Module.finrank ℝ (V.prod W) = sigPos P + sigPos Q := by
    rw [he.finrank_eq, Module.finrank_prod, hV, hW]
  rw [← hdim]
  apply le_sigPos_of_posDef
  intro v hv
  have hv' : he v ≠ 0 := fun h => hv (he.injective (by rw [map_zero, h]))
  have hprod := (hp.prod hq) (he v) hv'
  change 0 < P ((he v).1 : M) + Q ((he v).2 : N) at hprod
  change 0 < P v.val.1 + Q v.val.2
  have hfst : ((he v).1 : M) = v.val.1 := rfl
  have hsnd : ((he v).2 : N) = v.val.2 := rfl
  rwa [hfst, hsnd] at hprod

private theorem quadraticSignature_prod {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (P : QuadraticForm ℝ M) (Q : QuadraticForm ℝ N) :
    quadraticSignature (P.prod Q) = quadraticSignature P + quadraticSignature Q := by
  have hp := sigPos_prod_lower P Q
  have hn := sigPos_prod_lower (-P) (-Q)
  have hneg : (-P).prod (-Q) = -(P.prod Q) := by
    ext v
    simp [add_comm]
  rw [hneg, sigPos_neg, sigPos_neg, sigPos_neg] at hn
  have H := sigPos_add_sigNeg_add_radical (Q := P.prod Q)
  have HP := sigPos_add_sigNeg_add_radical (Q := P)
  have HQ := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [radical_prod, (submoduleProdEquiv P.radical Q.radical).finrank_eq,
    Module.finrank_prod, Module.finrank_prod] at H
  unfold quadraticSignature
  omega

private theorem eventual_eq_matrixSignature_of_det_ne_zero
    {d : Type*} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ}
    (hA : A.transpose = A) (hdet : A.det ≠ 0) :
    ∀ᶠ P in 𝓝 A, P.transpose = P → matrixSignature P = matrixSignature A := by
  have h := eventual_eq_inertia_of_radical_finrank (x := A)
    (Q := fun Q : Matrix d d ℝ => Q.toQuadraticForm') continuous_quadraticMatrix
  have hdet' : ∀ᶠ P : Matrix d d ℝ in 𝓝 A, P.det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt) (isOpen_ne.mem_nhds hdet)
  have hr {P : Matrix d d ℝ} (hs : P.transpose = P) (hd : P.det ≠ 0) :
      Module.finrank ℝ P.toQuadraticForm'.radical = 0 := by
    rw [matrixQuadratic_radical hs, Submodule.finrank_eq_zero, ← not_ne_iff,
      ← LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.det_toLin']
    exact hd
  filter_upwards [h, hdet'] with P hP hPdet hPs
  obtain ⟨hp, hn⟩ := hP ((hr hPs hPdet).trans (hr hA hdet).symm)
  simp only [matrixSignature_eq, quadraticSignature, hp, hn]

private theorem quadraticMatrix_apply {l : Type*} [Fintype l] [DecidableEq l] (A : Matrix l l ℝ) (v : l → ℝ) :
    A.toQuadraticForm' v = v ⬝ᵥ A *ᵥ v := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']

private theorem matrixSignature_fromBlocks {k l : Type*} [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] (A : Matrix k k ℝ) (B : Matrix l l ℝ) :
    matrixSignature (Matrix.fromBlocks A 0 0 B) = matrixSignature A + matrixSignature B := by
  rw [matrixSignature_eq, matrixSignature_eq, matrixSignature_eq, ← quadraticSignature_prod]
  apply quadraticSignature_equiv
  refine ⟨{toLinearEquiv := LinearEquiv.sumPiEquivProdPi ℝ k l (fun _ => ℝ), map_app' := ?_}⟩
  intro v
  change A.toQuadraticForm' (v ∘ Sum.inl) + B.toQuadraticForm' (v ∘ Sum.inr) = _
  simp only [quadraticMatrix_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

private theorem matrixSignature_congr {k l : Type*} [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] (A : Matrix l l ℝ) (T : Matrix l k ℝ)
    (e : (k → ℝ) ≃ₗ[ℝ] l → ℝ) (he : ∀ v, e v = T *ᵥ v) :
    matrixSignature (T.transpose * A * T) = matrixSignature A := by
  rw [matrixSignature_eq, matrixSignature_eq]
  apply quadraticSignature_equiv
  refine ⟨{toLinearEquiv := e, map_app' := ?_}⟩
  intro v
  change A.toQuadraticForm' (e v) = (T.transpose * A * T).toQuadraticForm' v
  rw [quadraticMatrix_apply, quadraticMatrix_apply, he, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private theorem matrixSignature_congr_square {k : Type*} [Fintype k] [DecidableEq k]
    (A T : Matrix k k ℝ) (hT : T.det ≠ 0) :
    matrixSignature (T.transpose * A * T) = matrixSignature A :=
  matrixSignature_congr A T
    (Matrix.toLinearEquiv' T (Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hT)))
    (fun _ => rfl)

private theorem matrixSignature_zero {k : Type*} [Fintype k] [DecidableEq k] :
    matrixSignature (0 : Matrix k k ℝ) = 0 := by
  rw [matrixSignature_eq]
  have hzero : (0 : Matrix k k ℝ).toQuadraticForm' = 0 := by
    ext v
    simp [quadraticMatrix_apply]
  rw [hzero]
  simp [quadraticSignature, sigNeg]

private theorem matrixSignature_neg {k : Type*} [Fintype k] [DecidableEq k] (A : Matrix k k ℝ) :
    matrixSignature (-A) = -matrixSignature A := by
  rw [matrixSignature_eq, matrixSignature_eq, ← quadraticSignature_neg]
  congr 1
  ext v
  simp [quadraticMatrix_apply, Matrix.neg_mulVec, dotProduct_neg]

/-- Rescaling the kernel coordinates by the square root of the distance to the
crossing gives a nonsingular block diagonal limit. -/
private theorem matrixSignature_block_jump {k l : Type*} [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] {Q : ℝ → Matrix (k ⊕ l) (k ⊕ l) ℝ}
    {D : Matrix (k ⊕ l) (k ⊕ l) ℝ} {C : Matrix l l ℝ} {s : Set ℝ} {t ε : ℝ}
    (hQ : ∀ x ∈ s, (Q x).transpose = Q x) (ht : t ∈ s)
    (hQ0 : Q t = Matrix.fromBlocks 0 0 0 C) (hD : D.transpose = D)
    (hC : C.transpose = C) (hCdet : C.det ≠ 0)
    (hDdet : (D.submatrix Sum.inl Sum.inl).det ≠ 0)
    (hd : HasDerivWithinAt Q D s t) (hε : ε * ε = 1) :
    ∀ᶠ x in 𝓝[s ∩ {x | 0 < ε * (x - t)}] t,
      matrixSignature (Q x) = matrixSignature C +
        matrixSignature (ε • D.submatrix Sum.inl Sum.inl) := by
  classical
  let u : Set ℝ := s ∩ {x | 0 < ε * (x - t)}
  let F := 𝓝[u] t
  let r : ℝ → ℝ := fun x => Real.sqrt (ε * (x - t))
  let N : ℝ → Matrix (k ⊕ l) (k ⊕ l) ℝ := fun x =>
    Matrix.fromBlocks (ε • (slope Q t x).submatrix Sum.inl Sum.inl)
      ((ε * r x) • (slope Q t x).submatrix Sum.inl Sum.inr)
      ((ε * r x) • (slope Q t x).submatrix Sum.inr Sum.inl)
      ((Q x).submatrix Sum.inr Sum.inr)
  let L : Matrix (k ⊕ l) (k ⊕ l) ℝ :=
    Matrix.fromBlocks (ε • D.submatrix Sum.inl Sum.inl) 0 0 C
  have hsub : u ⊆ s \ {t} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hpos : 0 < ε * (x - t) := hx.2
    simpa only [mem_singleton_iff] using (show x ≠ t by rintro rfl; simp at hpos)
  have hslope : Tendsto (slope Q t) F (𝓝 D) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono _ hsub)
  have hq : Tendsto Q F (𝓝 (Q t)) :=
    hd.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left)
  have hr : Tendsto r F (𝓝 0) := by
    have hc : Continuous r := Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_id.sub continuous_const))
    simpa [r] using hc.continuousAt.continuousWithinAt.tendsto (s := u) (x := t)
  have hsc : Tendsto (fun x => ε * r x) F (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hr (a := ε)
  have hlim : Tendsto N F (𝓝 L) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hDij (i j : k ⊕ l) : Tendsto (fun x => slope Q t x i j) F (𝓝 (D i j)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hslope i) j
    have hQij (i j : k ⊕ l) : Tendsto (fun x => Q x i j) F (𝓝 (Q t i j)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hq i) j
    rcases i with i | i <;> rcases j with j | j
    · exact tendsto_const_nhds.mul (hDij (.inl i) (.inl j))
    · simpa [N, L] using hsc.mul (hDij (.inl i) (.inr j))
    · simpa [N, L] using hsc.mul (hDij (.inr i) (.inl j))
    · simpa [N, L, hQ0] using hQij (.inr i) (.inr j)
  have hL : L.transpose = L := by
    have hblock : (D.submatrix Sum.inl Sum.inl).transpose = D.submatrix Sum.inl Sum.inl :=
      congrArg (fun M : Matrix (k ⊕ l) (k ⊕ l) ℝ => M.submatrix Sum.inl Sum.inl) hD
    simp only [L, Matrix.fromBlocks_transpose, Matrix.transpose_smul, hblock,
      Matrix.transpose_zero, hC]
  have hεne : ε ≠ 0 := by rintro rfl; norm_num at hε
  have hLdet : L.det ≠ 0 := by
    dsimp only [L]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hεne) hDdet) hCdet
  have hevent := hlim (eventual_eq_matrixSignature_of_det_ne_zero hL hLdet)
  filter_upwards [hevent, self_mem_nhdsWithin (s := u) (a := t)] with x hx hx'
  have hsx : x ∈ s := hx'.1
  have hpos : 0 < ε * (x - t) := hx'.2
  have hrx : 0 < r x := Real.sqrt_pos.2 hpos
  have hr2 : ε * (r x * r x) = x - t := by
    have h := Real.mul_self_sqrt hpos.le
    change r x * r x = ε * (x - t) at h
    rw [h, ← mul_assoc, hε, one_mul]
  let w : k ⊕ l → ℝ := Sum.elim (fun _ => r x) (fun _ => 1)
  let T : Matrix (k ⊕ l) (k ⊕ l) ℝ := Matrix.diagonal w
  have hT : T.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by cases i <;> simp [w, hrx.ne']
  have hentry (i j : k ⊕ l) (hzero : Q t i j = 0) :
      Q x i j = (x - t) * slope Q t x i j := by
    have h := congr_fun (congr_fun (sub_smul_slope_vadd Q t x) i) j
    change (x - t) * slope Q t x i j + Q t i j = Q x i j at h
    rw [hzero, add_zero] at h
    exact h.symm
  have hscale : T.transpose * N x * T = Q x := by
    ext i j
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases i with i | i <;> rcases j with j | j
    · rw [hentry _ _ (by simp [hQ0]), ← hr2]
      simp [w, N]
      ring
    · rw [hentry _ _ (by simp [hQ0]), ← hr2]
      simp [w, N]
      ring
    · rw [hentry _ _ (by simp [hQ0]), ← hr2]
      simp [w, N]
      ring
    · simp [w, N]
  have hNs : (N x).transpose = N x := by
    have hslope' : (slope Q t x).transpose = slope Q t x := by
      rw [slope_def_module, Matrix.transpose_smul, Matrix.transpose_sub, hQ x hsx, hQ t ht]
    have hsymm (i j : k ⊕ l) : slope Q t x j i = slope Q t x i j :=
      congr_fun (congr_fun hslope' i) j
    have hsymm' (i j : k ⊕ l) : Q x j i = Q x i j :=
      congr_fun (congr_fun (hQ x hsx) i) j
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [N, hsymm, hsymm']
  rw [← hscale, matrixSignature_congr_square _ _ hT, hx hNs,
    show matrixSignature L = _ from matrixSignature_fromBlocks _ _, add_comm]

private theorem det_ne_zero_of_mulVec_ker {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (h : ∀ v, A *ᵥ v = 0 → v = 0) : A.det ≠ 0 := by
  rw [ne_eq, ← LinearMap.det_toLin', LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff,
    Submodule.eq_bot_iff]
  exact h

private theorem matrixSignature_jump {d : Type*} [Fintype d] [DecidableEq d]
    {Q : ℝ → Matrix d d ℝ} {D : Matrix d d ℝ} {s : Set ℝ} {t ε : ℝ}
    (hQ : ∀ x ∈ s, (Q x).transpose = Q x) (ht : t ∈ s) (hD : D.transpose = D)
    (hd : HasDerivWithinAt Q D s t) (hε : ε * ε = 1)
    (hreg : ∀ v : d → ℝ, Q t *ᵥ v = 0 →
      (∀ w : d → ℝ, Q t *ᵥ w = 0 → w ⬝ᵥ D *ᵥ v = 0) → v = 0) :
    ∀ᶠ x in 𝓝[s ∩ {x | 0 < ε * (x - t)}] t,
      matrixSignature (Q x) = matrixSignature (Q t) +
        formSignature (Matrix.toLin' (Q t)).ker (fun v => ε * (v ⬝ᵥ D *ᵥ v)) := by
  classical
  let K := (Matrix.toLin' (Q t)).ker
  obtain ⟨W, hKW⟩ := K.exists_isCompl
  let k := Fin (Module.finrank ℝ K)
  let l := Fin (Module.finrank ℝ W)
  let eK : (k → ℝ) ≃ₗ[ℝ] K := (Module.finBasis ℝ K).equivFun.symm
  let eW : (l → ℝ) ≃ₗ[ℝ] W := (Module.finBasis ℝ W).equivFun.symm
  let e : (k ⊕ l → ℝ) ≃ₗ[ℝ] d → ℝ :=
    (LinearEquiv.sumPiEquivProdPi ℝ k l (fun _ => ℝ)).trans
      ((eK.prodCongr eW).trans (K.prodEquivOfIsCompl W hKW))
  let T : Matrix d (k ⊕ l) ℝ := LinearMap.toMatrix' e.toLinearMap
  have he v : T *ᵥ v = e v := by
    change Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap) v = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  have heK (v : k → ℝ) : e (Sum.elim v 0) = (eK v : d → ℝ) := by
    change K.prodEquivOfIsCompl W hKW (eK v, eW 0) = _
    simp [Submodule.coe_prodEquivOfIsCompl']
  have heW (v : l → ℝ) : e (Sum.elim 0 v) = (eW v : d → ℝ) := by
    change K.prodEquivOfIsCompl W hKW (eK 0, eW v) = _
    simp [Submodule.coe_prodEquivOfIsCompl']
  let F : Matrix d d ℝ →ₗ[ℝ] Matrix (k ⊕ l) (k ⊕ l) ℝ :=
    { toFun := fun A => T.transpose * A * T
      map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  let Q' := F ∘ Q
  let D' := F D
  let C := (Q' t).submatrix Sum.inr Sum.inr
  have hQ's (x : ℝ) (hx : x ∈ s) : (Q' x).transpose = Q' x := by
    change (T.transpose * Q x * T).transpose = T.transpose * Q x * T
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ x hx, Matrix.mul_assoc]
  have hD's : D'.transpose = D' := by
    change (T.transpose * D * T).transpose = T.transpose * D * T
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hD, Matrix.mul_assoc]
  have hCs : C.transpose = C := congrArg
    (fun M : Matrix (k ⊕ l) (k ⊕ l) ℝ => M.submatrix Sum.inr Sum.inr) (hQ's t ht)
  have hpd : HasDerivWithinAt Q' D' s t := F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hpair (A : Matrix d d ℝ) (v w : k ⊕ l → ℝ) :
      v ⬝ᵥ (F A) *ᵥ w = e v ⬝ᵥ A *ᵥ e w := by
    change v ⬝ᵥ (T.transpose * A * T) *ᵥ w = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, he, he,
      dotProduct_comm]
  have hQ'col (v : k → ℝ) : Q' t *ᵥ Sum.elim v 0 = 0 := by
    have hker : Q t *ᵥ (eK v : d → ℝ) = 0 := (eK v).property
    change (T.transpose * Q t * T) *ᵥ Sum.elim v 0 = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he, heK, hker, Matrix.mulVec_zero]
  have hzero (i : k ⊕ l) (j : k) : Q' t i (.inl j) = 0 := by
    have hs : Sum.elim (Pi.single j (1 : ℝ)) (0 : l → ℝ) = Pi.single (Sum.inl j) 1 := by
      ext a
      cases a <;> simp [Pi.single_apply]
    simpa only [hs, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using
      congr_fun (hQ'col (Pi.single j 1)) i
  have hQ'0 : Q' t = Matrix.fromBlocks 0 0 0 C := by
    ext i j
    rcases j with j | j
    · rcases i with i | i <;> simp [hzero]
    · rcases i with i | i
      · have hs : Q' t (.inl i) (.inr j) = Q' t (.inr j) (.inl i) :=
          congr_fun (congr_fun (hQ's t ht) (Sum.inr j)) (Sum.inl i)
        simpa [hzero] using hs
      · rfl
  have hCdet : C.det ≠ 0 := by
    apply det_ne_zero_of_mulVec_ker
    intro v hv
    have hz : Q' t *ᵥ Sum.elim 0 v = 0 := by
      rw [hQ'0, Matrix.fromBlocks_mulVec]
      ext i
      cases i <;> simp [Function.comp_def, hv]
    have hker : Q t *ᵥ e (Sum.elim 0 v) = 0 := by
      ext i
      obtain ⟨u, hu⟩ := e.surjective (Pi.single i 1)
      have hp := hpair (Q t) u (Sum.elim 0 v)
      change u ⬝ᵥ (Q' t) *ᵥ Sum.elim 0 v = _ at hp
      simpa [hu, hz, single_dotProduct] using hp.symm
    have hk : e (Sum.elim 0 v) ∈ K := hker
    have hw : e (Sum.elim 0 v) ∈ W := by rw [heW]; exact (eW v).property
    have hKW' : e (Sum.elim 0 v) ∈ (⊥ : Submodule ℝ (d → ℝ)) := by
      rw [← hKW.inf_eq_bot]
      exact ⟨hk, hw⟩
    have hv0 : Sum.elim (0 : k → ℝ) v = (0 : k ⊕ l → ℝ) :=
      e.injective (by simpa using hKW')
    ext j
    exact congr_fun hv0 (.inr j)
  have hblock (v w : k → ℝ) : Sum.elim v 0 ⬝ᵥ D' *ᵥ Sum.elim w 0 =
      v ⬝ᵥ (D'.submatrix Sum.inl Sum.inl) *ᵥ w := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks D']
    rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, zero_dotProduct, add_zero]
    change v ⬝ᵥ ((D'.toBlocks₁₁ *ᵥ w) + D'.toBlocks₁₂ *ᵥ (0 : l → ℝ)) = _
    rw [Matrix.mulVec_zero, add_zero]
    rfl
  have hDdet : (D'.submatrix Sum.inl Sum.inl).det ≠ 0 := by
    apply det_ne_zero_of_mulVec_ker
    intro v hv
    have hker : Q t *ᵥ e (Sum.elim v 0) = 0 := by
      rw [heK]
      exact (eK v).property
    have hform : ∀ w : d → ℝ, Q t *ᵥ w = 0 → w ⬝ᵥ D *ᵥ e (Sum.elim v 0) = 0 := by
      intro w hw
      obtain ⟨u, hu⟩ := eK.surjective ⟨w, hw⟩
      have hu' : e (Sum.elim u 0) = w := (heK u).trans (congrArg Subtype.val hu)
      have hp := hpair D (Sum.elim u 0) (Sum.elim v 0)
      rw [hu'] at hp
      rw [← hp]
      change Sum.elim u 0 ⬝ᵥ D' *ᵥ Sum.elim v 0 = 0
      rw [hblock, hv, dotProduct_zero]
    have hv0 : Sum.elim v (0 : l → ℝ) = (0 : k ⊕ l → ℝ) :=
      e.injective ((hreg _ hker hform).trans e.map_zero.symm)
    ext j
    exact congr_fun hv0 (.inl j)
  have hpres (x : ℝ) : matrixSignature (Q' x) = matrixSignature (Q x) :=
    matrixSignature_congr _ _ e fun v => (he v).symm
  have hCq : matrixSignature C = matrixSignature (Q t) := by
    rw [← hpres t, hQ'0, matrixSignature_fromBlocks, matrixSignature_zero, zero_add]
  have hres : matrixSignature (ε • D'.submatrix Sum.inl Sum.inl) =
      formSignature K (fun v => ε * (v ⬝ᵥ D *ᵥ v)) := by
    have happ (v : d → ℝ) : (ε • D).toQuadraticForm' v = ε * (v ⬝ᵥ D *ᵥ v) := by
      simp [quadraticMatrix_apply, Matrix.smul_mulVec, dotProduct_smul]
    simp_rw [← happ]
    rw [matrixSignature_eq, formSignature_eq_quadraticSignature]
    apply quadraticSignature_equiv
    refine ⟨{toLinearEquiv := eK, map_app' := ?_}⟩
    intro v
    change (ε • D).toQuadraticForm' (eK v : d → ℝ) =
      (ε • D'.submatrix Sum.inl Sum.inl).toQuadraticForm' v
    rw [happ, ← heK, ← hpair]
    change ε * (Sum.elim v 0 ⬝ᵥ D' *ᵥ Sum.elim v 0) = _
    rw [hblock, quadraticMatrix_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  filter_upwards [matrixSignature_block_jump hQ's ht hQ'0 hD's hCs hCdet hDdet hpd hε]
    with x hx
  rw [hpres, hCq, hres] at hx
  exact hx

/-- A cut chart records the same signed inertia jump as the graph crossing form. -/
private theorem crossingChart_signature_jump {n : ℕ} {p : ℝ → GroupedRealMatrix n} {B : GroupedRealMatrix n}
    {t ε : ℝ} (hp : IsPath p 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hpd : DifferentiableWithinAt ℝ p (Set.Icc 0 1) t)
    (hB : IsSymplectic B) (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0)
    (hAB : (p t - B).det ≠ 0) (hε : ε * ε = 1)
    (hreg : ∀ v ∈ crossingSpace false (p t),
      (∀ w ∈ crossingSpace false (p t), crossingBilinear p t v w = 0) → v = 0) :
    ∀ᶠ x in 𝓝[Set.Icc 0 1 ∩ {x | 0 < ε * (x - t)}] t,
      matrixSignature (crossingChart B (p x)) = matrixSignature (crossingChart B (p t)) +
        formSignature (crossingSpace false (p t)) (fun v => ε * crossingBilinear p t v v) := by
  classical
  let i := Set.Icc (0 : ℝ) 1
  let s : Set ℝ := {x ∈ i | (p x - B).det ≠ 0}
  let Q := crossingChart B ∘ p
  let D := derivWithin Q i t
  let J := canonicalJ n
  have hs : s ∈ 𝓝[i] t := by
    have hc : ContinuousWithinAt (fun x => (p x - B).det) i t :=
      ((continuous_id.matrix_det).comp_continuousOn (hp.1.sub continuousOn_const)) t ht
    filter_upwards [hc (isOpen_ne.mem_nhds hAB), self_mem_nhdsWithin (s := i) (a := t)] with x hx hxi
    exact ⟨hxi, hx⟩
  have hsub : s ⊆ i := fun _ hx => hx.1
  have hns : 𝓝[s] t = 𝓝[i] t := le_antisymm (nhdsWithin_mono _ hsub) (nhdsWithin_le_iff.mpr hs)
  have hd : HasDerivWithinAt Q D i t :=
    (hasDerivWithinAt_crossingChart hpd.hasDerivWithinAt hAB).differentiableWithinAt.hasDerivWithinAt
  have hds : HasDerivWithinAt Q D s t := hd.mono hsub
  have hQ x (hx : x ∈ s) : (Q x).transpose = Q x :=
    crossingChart_symmetric (hp.2 x hx.1) hB hx.2 hIB
  have ht' : t ∈ s := ⟨ht, hAB⟩
  have hD : D.transpose = D := by
    let T := (Matrix.transposeLinearEquiv (Coord n) (Coord n) ℝ ℝ).toLinearMap.toContinuousLinearMap
    have hT : HasDerivWithinAt (fun x => (Q x).transpose) D.transpose s t :=
      T.hasFDerivAt.comp_hasDerivWithinAt t hds
    have hT' := hT.congr (fun x hx => (hQ x hx).symm) (hQ t ht').symm
    have hu := (uniqueDiffOn_Icc_zero_one t ht).mono_nhds hns.ge
    exact (hT'.derivWithin hu).symm.trans (hds.derivWithin hu)
  let E : (Coord n → ℝ) ≃ₗ[ℝ] Coord n → ℝ := Matrix.toLinearEquiv' (1 - B)
    (Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hIB))
  let W := crossingSpace false (p t)
  let K := (Matrix.toLin' (Q t)).ker
  have hker (v : Coord n → ℝ) : Q t *ᵥ E v = 0 ↔ v ∈ W :=
    crossingChart_mulVec_zero_iff hB hAB hIB v
  have hpair (v w : Coord n → ℝ) (hv : v ∈ W) (hw : w ∈ W) :
      E v ⬝ᵥ D *ᵥ E w = crossingBilinear p t v w :=
    crossingChart_derivative_form ht hp hpd hB hAB hv hw
  have hreg' : ∀ v : Coord n → ℝ, Q t *ᵥ v = 0 →
      (∀ w : Coord n → ℝ, Q t *ᵥ w = 0 → w ⬝ᵥ D *ᵥ v = 0) → v = 0 := by
    intro v
    obtain ⟨v, rfl⟩ := E.surjective v
    intro hv hform
    have hv' := (hker v).mp hv
    have hvzero := hreg v hv' fun w hw => by
      rw [← hpair v w hv' hw]
      rw [← Matrix.dotProduct_transpose_mulVec D (E w) (E v), hD]
      exact hform (E w) ((hker w).mpr hw)
    rw [hvzero, map_zero]
  have hsig : formSignature K (fun v => ε * (v ⬝ᵥ D *ᵥ v)) =
      formSignature W (fun v => ε * crossingBilinear p t v v) := by
    have hmap : W.map E.toLinearMap = K := by
      ext v
      obtain ⟨v, rfl⟩ := E.surjective v
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨w, hw, he⟩
        exact (hker v).2 (E.injective he ▸ hw)
      · intro h
        exact ⟨v, (hker v).1 h, rfl⟩
    let e : W ≃ₗ[ℝ] K := (E.submoduleMap W).trans (LinearEquiv.ofEq _ _ hmap)
    let M : GroupedRealMatrix n := -(J * pathDerivative p t)
    have happ (A : GroupedRealMatrix n) (v : Coord n → ℝ) :
        (ε • A).toQuadraticForm' v = ε * (v ⬝ᵥ A *ᵥ v) := by
      simp [quadraticMatrix_apply, Matrix.smul_mulVec, dotProduct_smul]
    have hgraph (v : Coord n → ℝ) (hv : v ∈ W) : v ⬝ᵥ M *ᵥ v = crossingBilinear p t v v := by
      simp only [M, J, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
        crossingBilinear, crossingSpace_iff_fixed.mp hv, omegaR_dot]
    calc
      _ = quadraticSignature ((ε • D).toQuadraticForm'.restrict K) := by
        simp_rw [← happ, formSignature_eq_quadraticSignature]
      _ = quadraticSignature ((ε • M).toQuadraticForm'.restrict W) := by
        symm
        apply quadraticSignature_equiv
        refine ⟨{toLinearEquiv := e, map_app' := ?_}⟩
        intro v
        change (ε • D).toQuadraticForm' (E v) = (ε • M).toQuadraticForm' v
        rw [happ, happ, hpair _ _ v.property v.property, hgraph _ v.property]
      _ = _ := by
        rw [← formSignature_eq_quadraticSignature]
        unfold formSignature positiveInertia
        congr 1 <;> apply congrArg Int.ofNat
        all_goals
          apply congrArg (fun S : Finset ℕ => S.sup id)
          apply Finset.filter_congr
          intro k _
          simp only [happ]
          exact exists_congr fun L => and_congr_right fun hL => and_congr_right fun _ =>
            forall₂_congr fun v hv => by rw [hgraph v (hL hv)]
  have h := matrixSignature_jump hQ ht' hD hds hε hreg'
  rw [nhdsWithin_inter, hns, ← nhdsWithin_inter] at h
  filter_upwards [h] with x hx
  exact hx.trans (congrArg _ hsig)

private def crossingStep (c x : ℝ) : ℤ := if x < c then -1 else if c < x then 1 else 0

private theorem crossingStep_eventually_eq {c t : ℝ} (h : c ≠ t) :
    ∀ᶠ x in 𝓝 t, crossingStep c x = crossingStep c t := by
  rcases lt_or_gt_of_ne h with hct | htc
  · filter_upwards [Ioi_mem_nhds hct] with x hx
    have hcx : c < x := hx
    simp [crossingStep, hct, hcx, hct.not_gt, hcx.not_gt]
  · filter_upwards [Iio_mem_nhds htc] with x hx
    have hxc : x < c := hx
    simp [crossingStep, htc, hxc]

private def regularNodes {n : ℕ} {p : ℝ → GroupedRealMatrix n} (hp : IsRegular false p) : Finset ℝ :=
  (regular_crossings_finite hp).toFinset ∪ {0, 1}

private def regularPotential {n : ℕ} {p : ℝ → GroupedRealMatrix n} (hp : IsRegular false p)
    (x : ℝ) : ℤ := ∑ c ∈ regularNodes hp, crossingStep c x * crossingSignature false p c

private theorem crossingSignature_eq_zero_of_not_mem_nodes {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    (hp : IsRegular false p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : t ∉ regularNodes hp) :
    crossingSignature false p t = 0 := by
  have ht0 : t ≠ 0 := fun h0 => h (by simp [regularNodes, h0])
  have ht1 : t ≠ 1 := fun h1 => h (by simp [regularNodes, h1])
  have hint : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩
  have hbot : crossingSpace false (p t) = ⊥ := by
    by_contra hc
    have hmem : t ∈ crossings false p := ⟨hint, hc⟩
    exact h (by simp [regularNodes, hmem])
  simp only [crossingSignature, hbot, formSignature_bot]

private theorem regularPotential_eventually {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    (hp : IsRegular false p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ x in 𝓝 t, regularPotential hp x = regularPotential hp t +
      crossingStep t x * crossingSignature false p t := by
  classical
  let S := regularNodes hp
  have hne : ∀ᶠ x in 𝓝 t, ∀ c ∈ S.erase t, crossingStep c x = crossingStep c t :=
    (Filter.eventually_all_finset _).mpr fun _ hc => crossingStep_eventually_eq (Finset.mem_erase.mp hc).1
  filter_upwards [hne] with x hx
  have hsum : (∑ c ∈ S.erase t, crossingStep c x * crossingSignature false p c) =
      ∑ c ∈ S.erase t, crossingStep c t * crossingSignature false p c := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [hx c hc]
  change (∑ c ∈ S, crossingStep c x * crossingSignature false p c) =
    (∑ c ∈ S, crossingStep c t * crossingSignature false p c) +
      crossingStep t x * crossingSignature false p t
  by_cases hmem : t ∈ S
  · rw [← Finset.sum_erase_add S _ hmem, hsum, ← Finset.sum_erase_add S (fun c =>
      crossingStep c t * crossingSignature false p c) hmem]
    simp [crossingStep]
  · rw [Finset.erase_eq_of_notMem hmem] at hsum
    rw [hsum, crossingSignature_eq_zero_of_not_mem_nodes hp ht hmem, mul_zero, add_zero]

private theorem regularPotential_sub_eq {n : ℕ} {p : ℝ → GroupedRealMatrix n} (hp : IsRegular false p) :
    regularPotential hp 1 - regularPotential hp 0 = crossingSignature false p 0 +
      2 * interiorCrossingSum false p + crossingSignature false p 1 := by
  classical
  let S := (regular_crossings_finite hp).toFinset
  have hDis : Disjoint S ({0, 1} : Finset ℝ) := by
    apply Finset.disjoint_left.mpr
    intro c hc h
    have hint : c ∈ Set.Ioo (0 : ℝ) 1 := ((Set.Finite.mem_toFinset _).mp hc).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp at hint
  have hfull (c : ℝ) (hc : c ∈ S) : crossingStep c 1 - crossingStep c 0 = 2 := by
    have hint : c ∈ Set.Ioo (0 : ℝ) 1 := ((Set.Finite.mem_toFinset _).mp hc).1
    simp [crossingStep, hint.1, hint.2, hint.2.not_gt]
  change (∑ c ∈ S ∪ {0, 1}, crossingStep c 1 * crossingSignature false p c) -
      (∑ c ∈ S ∪ {0, 1}, crossingStep c 0 * crossingSignature false p c) = _
  rw [← Finset.sum_sub_distrib, Finset.sum_union hDis]
  simp only [← sub_mul]
  have hd : (∑ c ∈ S, (crossingStep c 1 - crossingStep c 0) * crossingSignature false p c) =
      ∑ c ∈ S, 2 * crossingSignature false p c := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [hfull c hc]
  rw [hd, ← Finset.mul_sum, Finset.sum_pair zero_ne_one]
  unfold interiorCrossingSum
  rw [dif_pos (regular_crossings_finite hp)]
  change _ = crossingSignature false p 0 + 2 * (∑ c ∈ S, crossingSignature false p c) +
    crossingSignature false p 1
  norm_num [crossingStep]
  ring

private theorem formSignature_neg_function {d : Type*} [Fintype d] [DecidableEq d]
    (W : Submodule ℝ (d → ℝ)) (q : (d → ℝ) → ℝ) :
    formSignature W (fun v => -q v) = -formSignature W q := by
  unfold formSignature
  simp only [neg_neg]
  change (positiveInertia W (fun v => -q v) : ℤ) - positiveInertia W q = _
  omega

/-- On a chart, the cumulative signed crossings and the chart signature have
identical increments near each point of a regular path. -/
private theorem crossingChart_regularPotential_eventually {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    {B : GroupedRealMatrix n} {t : ℝ} (hp : IsRegular false p) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hB : IsSymplectic B) (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0)
    (hAB : (p t - B).det ≠ 0) :
    ∀ᶠ x in 𝓝[Set.Icc 0 1] t, matrixSignature (crossingChart B (p x)) - regularPotential hp x =
      matrixSignature (crossingChart B (p t)) - regularPotential hp t := by
  let i := Set.Icc (0 : ℝ) 1
  have hpd := (hp.2.1 t ht).differentiableWithinAt (by simp)
  have hL := crossingChart_signature_jump hp.1 ht hpd hB hIB hAB
    (ε := -1) (by norm_num) (hp.2.2 t ht)
  have hR := crossingChart_signature_jump hp.1 ht hpd hB hIB hAB
    (ε := 1) (by norm_num) (hp.2.2 t ht)
  have hleft : {x : ℝ | 0 < -1 * (x - t)} = Iio t := by ext x; simp
  have hright : {x : ℝ | 0 < 1 * (x - t)} = Ioi t := by ext x; simp
  rw [hleft] at hL
  rw [hright] at hR
  simp only [one_mul, neg_one_mul, formSignature_neg_function] at hL hR
  have hpot := regularPotential_eventually hp ht
  have hpartition : i = (i ∩ Iio t) ∪ (i ∩ Ioi t) ∪ {t} := by
    ext x
    change _ ↔ (_ ∨ _) ∨ x = t
    constructor
    · intro hx
      rcases lt_trichotomy x t with hxt | rfl | htx
      · exact Or.inl (Or.inl ⟨hx, hxt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hx, htx⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | rfl)
      · exact hx
      · exact hx
      · exact ht
  change ∀ᶠ x in 𝓝[i] t, _
  rw [hpartition, nhdsWithin_union, nhdsWithin_union, eventually_sup, eventually_sup,
    nhdsWithin_singleton, eventually_pure]
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · filter_upwards [hL, hpot.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := i ∩ Iio t) (a := t)] with x hx hpx hmem
    have hxt : x < t := hmem.2
    simp only [crossingStep, if_pos hxt, neg_one_mul] at hpx
    rw [hx, hpx, crossingSignature]
    ring
  · filter_upwards [hR, hpot.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := i ∩ Ioi t) (a := t)] with x hx hpx hmem
    have hxt : t < x := hmem.2
    simp only [crossingStep, if_neg hxt.not_gt, if_pos hxt, one_mul] at hpx
    rw [hx, hpx, crossingSignature]
    ring

private theorem exponentialPath_analyticAt {n : ℕ} (S : GroupedRealMatrix n) (t : ℝ) :
    AnalyticAt ℝ (exponentialPath S) t := by
  let K : GroupedRealMatrix n := jMatrix n * S
  have hsmul : AnalyticAt ℝ (fun x : ℝ => x • K) t := analyticAt_id.smul analyticAt_const
  have he : AnalyticAt ℝ (NormedSpace.exp : GroupedRealMatrix n → GroupedRealMatrix n) (t • K) :=
    NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ) (t • K)
      (by rw [Metric.mem_eball, NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  exact AnalyticAt.comp (f := fun x : ℝ => x • K) he hsmul

private def rotatingPath {n : ℕ} (A : GroupedRealMatrix n) (a t : ℝ) : GroupedRealMatrix n :=
  A * exponentialPath (a • (1 : GroupedRealMatrix n)) t

private theorem rotatingPath_zero {n : ℕ} (A : GroupedRealMatrix n) (a : ℝ) :
    rotatingPath A a 0 = A := by simp [rotatingPath, exponentialPath_zero]

private theorem rotatingPath_rescale {n : ℕ} (A : GroupedRealMatrix n) (a t : ℝ) :
    rotatingPath A a t = rotatingPath A 1 (a * t) := by
  simp only [rotatingPath, exponentialPath, one_smul, mul_smul_comm, smul_smul, mul_comm t a]

private theorem rotatingPath_regular {n : ℕ} {A : GroupedRealMatrix n} {a : ℝ}
    (hA : IsSymplectic A) (ha : a ≠ 0) : IsRegular false (rotatingPath A a) := by
  let S : GroupedRealMatrix n := a • (1 : GroupedRealMatrix n)
  have hS : S.transpose = S := by simp [S, Matrix.transpose_smul]
  have he := exponentialPath_isPath hS
  have hc (x : ℝ) : AnalyticAt ℝ (rotatingPath A a) x :=
    analyticAt_const.mul (exponentialPath_analyticAt S x)
  have hsymp (t : ℝ) : IsSymplectic (rotatingPath A a t) :=
    mem_symplecticGroup.mp (mul_mem (mem_symplecticGroup.mpr hA)
      (mem_symplecticGroup.mpr (exponentialPath_symplectic hS t)))
  refine ⟨⟨continuousOn_const.mul he.1, fun t _ => hsymp t⟩,
    AnalyticOnNhd.contDiffOn_of_completeSpace (fun t _ => hc t), ?_⟩
  intro t ht v hmem hform
  have hv := hform v hmem
  let P := rotatingPath A a t
  let J : GroupedRealMatrix n := canonicalJ n
  have hder : pathDerivative (rotatingPath A a) t = P * (J * S) := by
    have hd : HasDerivAt (rotatingPath A a) (A * (exponentialPath S t * (jMatrix n * S))) t :=
      (exponentialPath_hasDerivAt S t).const_mul A
    calc
      pathDerivative (rotatingPath A a) t = A * (exponentialPath S t * (jMatrix n * S)) :=
        hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
      _ = P * (J * S) := by rw [jMatrix_eq, ← mul_assoc]; rfl
  have hP : P.transpose * J * P = J := hsymp t
  have hJ : J * J = -1 := Matrix.J_squared _ _
  rw [crossingBilinear, hder, omegaR_dot, ← Matrix.vecMul_transpose P,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec] at hv
  change -(v ⬝ᵥ (P.transpose * J) *ᵥ ((P * (J * S)) *ᵥ v)) = 0 at hv
  rw [Matrix.mulVec_mulVec, ← mul_assoc, hP, ← mul_assoc, hJ, Matrix.neg_mul, Matrix.one_mul,
    Matrix.neg_mulVec, dotProduct_neg, neg_neg] at hv
  simp only [S, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    mul_eq_zero, ha, false_or] at hv
  exact dotProduct_self_eq_zero.mp hv

private theorem cut_difference_on_regular_path {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    {B C : GroupedRealMatrix n} (hp : IsRegular false p) (hB : IsSymplectic B) (hC : IsSymplectic C)
    (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0) (hIC : ((1 : GroupedRealMatrix n) - C).det ≠ 0)
    (hpB : ∀ t ∈ Set.Icc (0 : ℝ) 1, (p t - B).det ≠ 0)
    (hpC : ∀ t ∈ Set.Icc (0 : ℝ) 1, (p t - C).det ≠ 0) :
    matrixSignature (crossingChart B (p 0)) - matrixSignature (crossingChart C (p 0)) =
      matrixSignature (crossingChart B (p 1)) - matrixSignature (crossingChart C (p 1)) := by
  let f : I → ℤ := fun t => matrixSignature (crossingChart B (p t)) -
    matrixSignature (crossingChart C (p t))
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨t, ht⟩
    have hc : Tendsto (Subtype.val : I → ℝ) (𝓝 ⟨t, ht⟩) (𝓝[Set.Icc 0 1] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall Subtype.property⟩
    have h1 := hc (crossingChart_regularPotential_eventually hp ht hB hIB (hpB t ht))
    have h2 := hc (crossingChart_regularPotential_eventually hp ht hC hIC (hpC t ht))
    filter_upwards [h1, h2] with x h1x h2x
    change matrixSignature (crossingChart B (p x)) - regularPotential hp x =
      matrixSignature (crossingChart B (p t)) - regularPotential hp t at h1x
    change matrixSignature (crossingChart C (p x)) - regularPotential hp x =
      matrixSignature (crossingChart C (p t)) - regularPotential hp t at h2x
    dsimp only [f]
    omega
  exact hf.apply_eq_of_preconnectedSpace 0 1

private theorem crossingChart_det_ne_zero {n : ℕ} {A B : GroupedRealMatrix n}
    (hA : IsSymplectic A) (hB : IsSymplectic B) (hAB : (A - B).det ≠ 0)
    (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0) (hAI : (A - 1).det ≠ 0) :
    (crossingChart B A).det ≠ 0 := by
  rw [ne_eq, ← LinearMap.det_toLin', LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff,
    ← matrixQuadratic_radical (crossingChart_symmetric hA hB hAB hIB), ← Submodule.finrank_eq_zero,
    crossingChart_radical_finrank hA hB hAB hIB, Submodule.finrank_eq_zero, ← not_ne_iff]
  exact mt crossingSpace_ne_bot_iff.mp hAI

private theorem continuousAt_crossingChart {n : ℕ} {B A : GroupedRealMatrix n}
    (hAB : (A - B).det ≠ 0) : ContinuousAt (crossingChart B) A := by
  have hc : Continuous (fun P : GroupedRealMatrix n => (P - B).det) :=
    (continuous_id.sub continuous_const).matrix_det
  exact (continuousOn_crossingChart B A hAB).continuousAt
    ((isOpen_ne.preimage hc).mem_nhds hAB)

/-- Changing a common cut changes the signature by a locally constant integer.
A short positive rotation carries nearby points into the same nonsingular
neighborhood, and the two signatures have equal increments on that rotation. -/
private theorem cut_difference_eventually {n : ℕ} {A B C : GroupedRealMatrix n}
    (hA : IsSymplectic A) (hB : IsSymplectic B) (hC : IsSymplectic C)
    (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0) (hIC : ((1 : GroupedRealMatrix n) - C).det ≠ 0)
    (hAB : (A - B).det ≠ 0) (hAC : (A - C).det ≠ 0) :
    ∀ᶠ P in 𝓝[{P | IsSymplectic P}] A,
      matrixSignature (crossingChart B P) - matrixSignature (crossingChart C P) =
        matrixSignature (crossingChart B A) - matrixSignature (crossingChart C A) := by
  let g : ℝ × GroupedRealMatrix n → GroupedRealMatrix n := fun z => rotatingPath z.2 1 z.1
  have hrot : Continuous (exponentialPath (1 : GroupedRealMatrix n)) :=
    continuous_iff_continuousAt.mpr fun t => (exponentialPath_hasDerivAt _ t).continuousAt
  have hg : Continuous g := by
    dsimp only [g, rotatingPath]
    rw [one_smul]
    exact continuous_snd.mul (hrot.comp continuous_fst)
  let Z := {z | (g z - B).det ≠ 0 ∧ (g z - C).det ≠ 0}
  have hZ : Z ∈ 𝓝 ((0 : ℝ), A) := by
    have hB' : ContinuousAt (fun z => (g z - B).det) (0, A) :=
      (hg.sub continuous_const).matrix_det.continuousAt
    have hC' : ContinuousAt (fun z => (g z - C).det) (0, A) :=
      (hg.sub continuous_const).matrix_det.continuousAt
    have hB0 : (g (0, A) - B).det ≠ 0 := by simpa [g, rotatingPath_zero] using hAB
    have hC0 : (g (0, A) - C).det ≠ 0 := by simpa [g, rotatingPath_zero] using hAC
    exact inter_mem (hB' (isOpen_ne.mem_nhds hB0)) (hC' (isOpen_ne.mem_nhds hC0))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hZ
  obtain ⟨b, hb, hUb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hU)
  have hIso := regular_crossing_isolated (rotatingPath_regular hA one_ne_zero) (t := 0)
    (by exact ⟨le_rfl, zero_le_one⟩)
  have hb' : 0 < min b 1 := lt_min hb zero_lt_one
  have hJ : Set.Ioc (0 : ℝ) (min b 1) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hb'
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0 := by
    apply nhdsWithin_le_iff.mpr
    exact mem_of_superset hJ fun t ht => ⟨⟨ht.1.le, ht.2.trans (min_le_right _ _)⟩, ne_of_gt ht.1⟩
  have hJe : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) (min b 1) := hJ
  obtain ⟨a, ha, hIna⟩ := (hJe.and (hIso.filter_mono hle)).exists
  have hV0 : A ∈ V := mem_of_mem_nhds hV
  have hUall (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : a * t ∈ U := by
    apply hUb
    exact ⟨mul_nonneg ha.1.le ht.1, (mul_le_of_le_one_right ha.1.le ht.2).trans
      (ha.2.trans (min_le_left _ _))⟩
  have hcuts (P : GroupedRealMatrix n) (hPV : P ∈ V) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (rotatingPath P a t - B).det ≠ 0 ∧ (rotatingPath P a t - C).det ≠ 0 := by
    have h := hUV (show (a * t, P) ∈ U ×ˢ V from ⟨hUall t ht, hPV⟩)
    simpa only [Z, g, mem_ofPred_eq, rotatingPath_rescale P a t] using h
  let R := rotatingPath A a 1
  have hRA : IsSymplectic R := (rotatingPath_regular hA ha.1.ne').1.2 1 (by simp)
  have hRI : (R - 1).det ≠ 0 := by simpa [R, rotatingPath_rescale] using hIna
  have hRB := (hcuts A hV0 1 (by simp)).1
  have hRC := (hcuts A hV0 1 (by simp)).2
  have hc : Continuous (fun P : GroupedRealMatrix n => rotatingPath P a 1) := continuous_id.mul continuous_const
  have hd : Tendsto (fun P => rotatingPath P a 1) (𝓝 A) (𝓝 R) := hc.continuousAt
  have hbT := (continuousAt_crossingChart hRB).tendsto.comp hd
  have hcT := (continuousAt_crossingChart hRC).tendsto.comp hd
  have hbEv := hbT.eventually (eventual_eq_matrixSignature_of_det_ne_zero
    (crossingChart_symmetric hRA hB hRB hIB) (crossingChart_det_ne_zero hRA hB hRB hIB hRI))
  have hcEv := hcT.eventually (eventual_eq_matrixSignature_of_det_ne_zero
    (crossingChart_symmetric hRA hC hRC hIC) (crossingChart_det_ne_zero hRA hC hRC hIC hRI))
  have hVe : ∀ᶠ P in 𝓝 A, P ∈ V := hV
  filter_upwards [hVe.filter_mono nhdsWithin_le_nhds, hbEv.filter_mono nhdsWithin_le_nhds,
    hcEv.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := {P | IsSymplectic P}) (a := A)]
    with P hPV hPB hPC hPS
  have hp := rotatingPath_regular (show IsSymplectic P from hPS) ha.1.ne'
  have hpB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := (hcuts P hPV t ht).1
  have hpC (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := (hcuts P hPV t ht).2
  have hd := cut_difference_on_regular_path hp hB hC hIB hIC hpB hpC
  have hdA := cut_difference_on_regular_path (rotatingPath_regular hA ha.1.ne') hB hC hIB hIC
    (fun t ht => (hcuts A hV0 t ht).1) (fun t ht => (hcuts A hV0 t ht).2)
  have hPb := hPB (crossingChart_symmetric (hp.1.2 1 (by simp)) hB (hpB 1 (by simp)) hIB)
  have hPc := hPC (crossingChart_symmetric (hp.1.2 1 (by simp)) hC (hpC 1 (by simp)) hIC)
  simp only [rotatingPath_zero] at hd hdA
  exact hd.trans ((congrArg₂ (· - ·) hPb hPc).trans hdA.symm)

end SignatureJump

section ChartIntegration

/-- Chart potentials may have jumps. Their differences on overlaps are locally
constant, so their increments can be added along a path. -/
private structure IndexCharts (X : Type*) [TopologicalSpace X] (ι : Type*) where
  dom : ι → Set X
  isOpen_dom : ∀ j, IsOpen (dom j)
  covers : ∀ x, ∃ j, x ∈ dom j
  potential : ι → X → ℤ
  compatible : ∀ j k, IsLocallyConstant (fun x : (dom j ∩ dom k : Set X) => potential j x - potential k x)

variable {X ι : Type*} [TopologicalSpace X]

private theorem chart_comparison (A : IndexCharts X ι) (p : C(I, X)) (j k : ι)
    {a b : I} (hab : a ≤ b) (h₁ : MapsTo p (Icc a b) (A.dom j))
    (h₂ : MapsTo p (Icc a b) (A.dom k)) :
    A.potential j (p b) - A.potential j (p a) = A.potential k (p b) - A.potential k (p a) := by
  let f : Icc a b → (A.dom j ∩ A.dom k : Set X) :=
    fun x => ⟨p x, ⟨h₁ x.2, h₂ x.2⟩⟩
  have hf : Continuous f := (p.continuous.comp continuous_subtype_val).subtype_mk _
  let _ : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h := ((A.compatible j k).comp_continuous hf).apply_eq_of_preconnectedSpace
    ⟨a, left_mem_Icc.mpr hab⟩ ⟨b, right_mem_Icc.mpr hab⟩
  change A.potential j (p a) - A.potential k (p a) =
    A.potential j (p b) - A.potential k (p b) at h
  omega

private def ChartPrimitive (A : IndexCharts X ι) (p : C(I, X)) (m : I) (w : I → ℤ) : Prop :=
  ∀ (j : ι) {a b : I}, a ≤ b → b ≤ m → MapsTo p (Icc a b) (A.dom j) →
    w b - w a = A.potential j (p b) - A.potential j (p a)

private theorem chartPrimitive_extend (A : IndexCharts X ι) (p : C(I, X)) (j : ι)
    {a b : I} (_hab : a ≤ b) (hj : MapsTo p (Icc a b) (A.dom j))
    {w : I → ℤ} (hw : ChartPrimitive A p a w) : ∃ w', ChartPrimitive A p b w' := by
  let w' : I → ℤ := fun t => if t ≤ a then w t else w a + (A.potential j (p t) - A.potential j (p a))
  have hleft {s : I} (hs : s ≤ a) : w' s = w s := if_pos hs
  have hright {s : I} (hs : a ≤ s) : w' s = w a + (A.potential j (p s) - A.potential j (p a)) := by
    rcases lt_or_eq_of_le hs with h | rfl
    · exact if_neg (not_le_of_gt h)
    · simp [w']
  refine ⟨w', ?_⟩
  intro k s t hst htb hk
  rcases le_or_gt t a with hta | hat
  · rw [hleft hta, hleft (hst.trans hta)]
    exact hw k hst hta hk
  · rcases le_or_gt a s with has | hsa
    · have h := chart_comparison A p j k hst
        (hj.mono_left (Icc_subset_Icc has htb)) hk
      rw [hright has, hright hat.le]
      omega
    · have h₁ := hw k hsa.le le_rfl (hk.mono_left (Icc_subset_Icc_right hat.le))
      have h₂ := chart_comparison A p j k hat.le
        (hj.mono_left (Icc_subset_Icc_right htb)) (hk.mono_left (Icc_subset_Icc_left hsa.le))
      rw [hleft hsa.le, hright hat.le]
      omega

private theorem chartPrimitive_exists (A : IndexCharts X ι) (p : C(I, X)) :
    ∃ w, ChartPrimitive A p 1 w := by
  let U : ι → Set I := fun j => p ⁻¹' A.dom j
  have hO (j : ι) : IsOpen (U j) := (A.isOpen_dom j).preimage p.continuous
  have hC : univ ⊆ ⋃ j, U j := fun t _ => mem_iUnion.mpr (A.covers (p t))
  obtain ⟨u, hu, hmono, ⟨m, hm⟩, hU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hO hC
  have H (n : ℕ) : ∃ w, ChartPrimitive A p (u n) w := by
    induction n with
    | zero =>
      rw [hu]
      refine ⟨fun _ => 0, ?_⟩
      intro j s t hst ht _
      have ht' : t = 0 := le_antisymm ht (show (0 : I) ≤ t from t.2.1)
      subst t
      have hs' : s = 0 := le_antisymm hst (show (0 : I) ≤ s from s.2.1)
      subst s
      simp
    | succ n IH =>
      obtain ⟨w, hw⟩ := IH
      obtain ⟨j, hj⟩ := hU n
      exact chartPrimitive_extend A p j (hmono (Nat.le_succ n)) hj hw
  simpa only [hm m le_rfl] using H m

private noncomputable def chartPrimitive (A : IndexCharts X ι) (p : C(I, X)) : I → ℤ :=
  (chartPrimitive_exists A p).choose

private theorem chartPrimitive_spec (A : IndexCharts X ι) (p : C(I, X)) :
    ChartPrimitive A p 1 (chartPrimitive A p) := (chartPrimitive_exists A p).choose_spec

private noncomputable def chartIntegral (A : IndexCharts X ι) (p : C(I, X)) : ℤ :=
  chartPrimitive A p 1 - chartPrimitive A p 0

private theorem chartIntegral_eq (A : IndexCharts X ι) (p : C(I, X)) {w : I → ℤ}
    (hw : ChartPrimitive A p 1 w) : chartIntegral A p = w 1 - w 0 := by
  let U : ι → Set I := fun j => p ⁻¹' A.dom j
  have hO (j : ι) : IsOpen (U j) := (A.isOpen_dom j).preimage p.continuous
  have hC : univ ⊆ ⋃ j, U j := fun t _ => mem_iUnion.mpr (A.covers (p t))
  obtain ⟨u, h0, hmono, ⟨m, hm⟩, hU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hO hC
  have H (n : ℕ) : chartPrimitive A p (u n) - chartPrimitive A p 0 = w (u n) - w 0 := by
    induction n with
    | zero => simp [h0]
    | succ n IH =>
      obtain ⟨j, hj⟩ := hU n
      have hn : u n ≤ u (n + 1) := hmono (Nat.le_succ n)
      have hn' : u (n + 1) ≤ (1 : I) := (u (n + 1)).2.2
      have h₁ := chartPrimitive_spec A p j hn hn' hj
      have h₂ := hw j hn hn' hj
      change chartPrimitive A p (u (n + 1)) - chartPrimitive A p 0 = w (u (n + 1)) - w 0
      omega
  simpa only [chartIntegral, hm m le_rfl] using H m

private theorem chartIntegral_const (A : IndexCharts X ι) (x : X) :
    chartIntegral A (ContinuousMap.const I x) = 0 := by
  have hw : ChartPrimitive A (ContinuousMap.const I x) 1 (fun _ => 0) := by
    intro j a b hab hb h
    simp
  simp [chartIntegral_eq A _ hw]

private def chartRow (H : C(I × I, X)) (s : I) : C(I, X) :=
  ⟨fun t => H (s, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

private def chartColumn (H : C(I × I, X)) (t : I) : C(I, X) :=
  ⟨fun s => H (s, t), H.continuous.comp (continuous_id.prodMk continuous_const)⟩

private theorem chartIntegral_homotopy (A : IndexCharts X ι) (H : C(I × I, X))
    (hl : ∀ s : I, H (s, 0) = H (0, 0)) (hr : ∀ s : I, H (s, 1) = H (0, 1)) :
    chartIntegral A (chartRow H 0) = chartIntegral A (chartRow H 1) := by
  let U : ι → Set (I × I) := fun j => H ⁻¹' A.dom j
  have hO (j : ι) : IsOpen (U j) := (A.isOpen_dom j).preimage H.continuous
  have hC : univ ⊆ ⋃ j, U j := fun t _ => mem_iUnion.mpr (A.covers (H t))
  obtain ⟨u, h0, hmono, ⟨m, hm⟩, hU⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hO hC
  let R (s : I) := chartPrimitive A (chartRow H s)
  let C (t : I) := chartPrimitive A (chartColumn H t)
  have hsq (i j : ℕ) :
      R (u (i + 1)) (u (j + 1)) - R (u i) (u (j + 1)) -
          (R (u (i + 1)) (u j) - R (u i) (u j)) =
        C (u (j + 1)) (u (i + 1)) - C (u (j + 1)) (u i) -
          (C (u j) (u (i + 1)) - C (u j) (u i)) := by
    obtain ⟨k, hk⟩ := hU i j
    have hi := hmono (Nat.le_succ i)
    have hj := hmono (Nat.le_succ j)
    have hRow (s : I) (hs : s ∈ Icc (u i) (u (i + 1))) :
        R s (u (j + 1)) - R s (u j) = A.potential k (H (s, u (j + 1))) - A.potential k (H (s, u j)) :=
      chartPrimitive_spec A _ k hj (u _).2.2 (fun _ ht => hk ⟨hs, ht⟩)
    have hCol (t : I) (ht : t ∈ Icc (u j) (u (j + 1))) :
        C t (u (i + 1)) - C t (u i) = A.potential k (H (u (i + 1), t)) - A.potential k (H (u i, t)) :=
      chartPrimitive_spec A _ k hi (u _).2.2 (fun _ hs => hk ⟨hs, ht⟩)
    have h₁ := hRow (u i) (left_mem_Icc.mpr hi)
    have h₂ := hRow (u (i + 1)) (right_mem_Icc.mpr hi)
    have h₃ := hCol (u j) (left_mem_Icc.mpr hj)
    have h₄ := hCol (u (j + 1)) (right_mem_Icc.mpr hj)
    omega
  have hline (i j : ℕ) :
      (R (u (i + 1)) (u j) - R (u i) (u j)) - (R (u (i + 1)) 0 - R (u i) 0) =
      (C (u j) (u (i + 1)) - C (u j) (u i)) - (C 0 (u (i + 1)) - C 0 (u i)) := by
    induction j with
    | zero => simp [h0]
    | succ j IH =>
      have h := hsq i j
      change (R (u (i + 1)) (u (j + 1)) - R (u i) (u (j + 1))) - (R (u (i + 1)) 0 - R (u i) 0) =
        (C (u (j + 1)) (u (i + 1)) - C (u (j + 1)) (u i)) - (C 0 (u (i + 1)) - C 0 (u i))
      omega
  have hvertical (j : ℕ) :
      (R (u j) 1 - R (u j) 0) - (R 0 1 - R 0 0) =
        (C 1 (u j) - C 1 0) - (C 0 (u j) - C 0 0) := by
    induction j with
    | zero => simp [h0]
    | succ j IH =>
      have h := hline j m
      rw [hm m le_rfl] at h
      change (R (u (j + 1)) 1 - R (u (j + 1)) 0) - (R 0 1 - R 0 0) =
        (C 1 (u (j + 1)) - C 1 0) - (C 0 (u (j + 1)) - C 0 0)
      omega
  have he := hvertical m
  rw [hm m le_rfl] at he
  have hleft : chartColumn H 0 = ContinuousMap.const I (H (0, 0)) :=
    ContinuousMap.ext hl
  have hright : chartColumn H 1 = ContinuousMap.const I (H (0, 1)) :=
    ContinuousMap.ext hr
  have hl0 : C 0 1 - C 0 0 = 0 := by
    change chartIntegral A (chartColumn H 0) = 0
    rw [hleft, chartIntegral_const]
  have hr0 : C 1 1 - C 1 0 = 0 := by
    change chartIntegral A (chartColumn H 1) = 0
    rw [hright, chartIntegral_const]
  change R 0 1 - R 0 0 = R 1 1 - R 1 0
  omega

private theorem chartIntegral_trans (A : IndexCharts X ι) {x y z : X} (p : Path x y) (q : Path y z) :
    chartIntegral A (p.trans q).toContinuousMap =
      chartIntegral A p.toContinuousMap + chartIntegral A q.toContinuousMap := by
  let m : I := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let clamp := projIcc (0 : ℝ) 1 zero_le_one
  let l : I → I := fun t => clamp (2 * t.val)
  let r : I → I := fun t => clamp (2 * t.val - 1)
  have hl {t : I} (h : t ≤ m) : (l t).val = 2 * t.val :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one (show 2 * t.val ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [t.2.1], by linarith [show t.val ≤ (1/2 : ℝ) from h]⟩))
  have hr {t : I} (h : m ≤ t) : (r t).val = 2 * t.val - 1 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one (show 2 * t.val - 1 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [show (1/2 : ℝ) ≤ t.val from h], by linarith [t.2.2]⟩))
  have hml : l m = 1 := Subtype.ext (by rw [hl le_rfl]; norm_num [m])
  have hmr : r m = 0 := Subtype.ext (by rw [hr le_rfl]; norm_num [m])
  have h0m : (0 : I) ≤ m := m.2.1
  have hm1 : m ≤ 1 := m.2.2
  have hp {t : I} (h : t ≤ m) : (p.trans q) t = p (l t) := by
    rw [← Path.extend_apply (p.trans q) t.2, ← Path.extend_apply p (l t).2, hl h]
    exact Path.extend_trans_of_le_half p q h
  have hq {t : I} (h : m ≤ t) : (p.trans q) t = q (r t) := by
    rw [← Path.extend_apply (p.trans q) t.2, ← Path.extend_apply q (r t).2, hr h]
    exact Path.extend_trans_of_half_le p q h
  let V := chartPrimitive A p.toContinuousMap
  let W := chartPrimitive A q.toContinuousMap
  let T := (p.trans q).toContinuousMap
  let F : I → ℤ := fun t => if t ≤ m then V (l t) else V 1 + W (r t) - W 0
  have hF₁ {t : I} (ht : t ≤ m) : F t = V (l t) := if_pos ht
  have hF₂ {t : I} (ht : m ≤ t) : F t = V 1 + W (r t) - W 0 := by
    rcases lt_or_eq_of_le ht with ht | rfl
    · exact if_neg (not_le_of_gt ht)
    · simp [F, hml, hmr]
  have hfirst (B : ι) {a b : I} (hab : a ≤ b) (hb : b ≤ m) (hB : MapsTo T (Icc a b) (A.dom B)) :
      F b - F a = A.potential B (T b) - A.potential B (T a) := by
    have ha := hab.trans hb
    have hlt : l a ≤ l b := by change (l a).val ≤ (l b).val; rw [hl ha, hl hb]; gcongr
    have hpiece : MapsTo p.toContinuousMap (Icc (l a) (l b)) (A.dom B) := by
      intro t ht
      have ht₁ : (l a).val ≤ t.val := ht.1
      have ht₂ : t.val ≤ (l b).val := ht.2
      rw [hl ha] at ht₁
      rw [hl hb] at ht₂
      let u : I := ⟨t.val / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      have hu : u ∈ Icc a b := ⟨by change a.val ≤ t.val / 2; linarith,
        by change t.val / 2 ≤ b.val; linarith⟩
      have hum := hu.2.trans hb
      have hlu : l u = t := Subtype.ext (by rw [hl hum]; dsimp [u]; ring)
      have hcut := hB hu
      change (p.trans q) u ∈ A.dom B at hcut
      rwa [hp hum, hlu] at hcut
    have he := chartPrimitive_spec A p.toContinuousMap B hlt (l b).2.2 hpiece
    rw [hF₁ ha, hF₁ hb]
    change V (l b) - V (l a) = A.potential B ((p.trans q) b) - A.potential B ((p.trans q) a)
    rw [hp ha, hp hb]
    exact he
  have hsecond (B : ι) {a b : I} (hab : a ≤ b) (ha : m ≤ a) (hB : MapsTo T (Icc a b) (A.dom B)) :
      F b - F a = A.potential B (T b) - A.potential B (T a) := by
    have hb := ha.trans hab
    have hrt : r a ≤ r b := by change (r a).val ≤ (r b).val; rw [hr ha, hr hb]; gcongr
    have hpiece : MapsTo q.toContinuousMap (Icc (r a) (r b)) (A.dom B) := by
      intro t ht
      have ht₁ : (r a).val ≤ t.val := ht.1
      have ht₂ : t.val ≤ (r b).val := ht.2
      rw [hr ha] at ht₁
      rw [hr hb] at ht₂
      let u : I := ⟨(t.val + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      have hu : u ∈ Icc a b := ⟨by change a.val ≤ (t.val + 1) / 2; linarith,
        by change (t.val + 1) / 2 ≤ b.val; linarith⟩
      have hum := ha.trans hu.1
      have hru : r u = t := Subtype.ext (by rw [hr hum]; dsimp [u]; ring)
      have hcut := hB hu
      change (p.trans q) u ∈ A.dom B at hcut
      rwa [hq hum, hru] at hcut
    have he := chartPrimitive_spec A q.toContinuousMap B hrt (r b).2.2 hpiece
    rw [hF₂ ha, hF₂ hb]
    change V 1 + W (r b) - W 0 - (V 1 + W (r a) - W 0) =
      A.potential B ((p.trans q) b) - A.potential B ((p.trans q) a)
    rw [hq ha, hq hb]
    change W (r b) - W (r a) = A.potential B (q (r b)) - A.potential B (q (r a)) at he
    omega
  have hF : ChartPrimitive A T 1 F := by
    intro B a b hab _ hB
    rcases le_or_gt b m with hb | hb
    · exact hfirst B hab hb hB
    · rcases le_or_gt m a with ha | ha
      · exact hsecond B hab ha hB
      · have h₁ := hfirst B ha.le le_rfl (hB.mono_left (Icc_subset_Icc_right hb.le))
        have h₂ := hsecond B hb.le le_rfl (hB.mono_left (Icc_subset_Icc_left ha.le))
        omega
  have h1 : r 1 = 1 := Subtype.ext (by rw [hr hm1]; norm_num)
  have h0 : l 0 = 0 := Subtype.ext (by rw [hl h0m]; norm_num)
  rw [chartIntegral_eq A T hF, hF₁ h0m, hF₂ hm1, h0, h1]
  change V 1 + W 1 - W 0 - V 0 = (V 1 - V 0) + (W 1 - W 0)
  omega

private abbrev SymplecticCut (n : ℕ) :=
  {B : GroupedRealMatrix n // IsSymplectic B ∧ ((1 : GroupedRealMatrix n) - B).det ≠ 0}

private def symplecticCharts (n : ℕ) : IndexCharts (SymplecticSpace n) (SymplecticCut n) where
  dom B := {P | (P.val - B.val).det ≠ 0}
  isOpen_dom B := isOpen_ne.preimage ((continuous_subtype_val.sub continuous_const).matrix_det)
  covers P := by
    obtain ⟨B, hB, hAB, hIB⟩ := exists_common_cut P.property
    exact ⟨⟨B, hB, hIB⟩, hAB⟩
  potential B P := matrixSignature (crossingChart B.val P.val)
  compatible B C := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro P
    have h := cut_difference_eventually P.val.property B.2.1 C.2.1 B.2.2 C.2.2 P.2.1 P.2.2
    have hcont : Continuous fun P : ({P : SymplecticSpace n | (P.val - B.val).det ≠ 0} ∩
          {P : SymplecticSpace n | (P.val - C.val).det ≠ 0} : Set (SymplecticSpace n)) => P.val.val :=
      continuous_subtype_val.comp continuous_subtype_val
    have ht : Tendsto (fun P' => P'.val.val) (𝓝 P) (𝓝[{P | IsSymplectic P}] P.val.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt, Eventually.of_forall fun P' => P'.val.property⟩
    exact ht h

private def chartRs {n : ℕ} (p : ℝ → GroupedRealMatrix n) (hp : IsPath p 1) : ℚ :=
  (chartIntegral (symplecticCharts n) (asPath p hp).toContinuousMap : ℚ) / 2

private theorem chartRs_eq_regularIndex {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    (hp : IsRegular false p) : chartRs p hp.1 = regularIndex false p := by
  let A := symplecticCharts n
  let P := (asPath p hp.1).toContinuousMap
  let w : I → ℤ := fun t => regularPotential hp t
  have hw : ChartPrimitive A P 1 w := by
    intro B a b hab _ hcut
    let f : Icc a b → ℤ := fun x => matrixSignature (crossingChart B.val (p x.val.val)) - w x.val
    have hf : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      have he := crossingChart_regularPotential_eventually hp t.val.2 B.2.1 B.2.2 (hcut t.2)
      have hcont : Continuous (fun x : Icc a b => x.val.val) := continuous_subtype_val.comp continuous_subtype_val
      have ht : Tendsto (fun x : Icc a b => x.val.val) (𝓝 t) (𝓝[Set.Icc (0 : ℝ) 1] t.val.val) :=
        tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt, Eventually.of_forall fun y => y.val.2⟩
      exact ht he
    let _ : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have he := hf.apply_eq_of_preconnectedSpace ⟨a, left_mem_Icc.mpr hab⟩ ⟨b, right_mem_Icc.mpr hab⟩
    change matrixSignature (crossingChart B.val (p a)) - w a =
      matrixSignature (crossingChart B.val (p b)) - w b at he
    change w b - w a = matrixSignature (crossingChart B.val (p b)) -
      matrixSignature (crossingChart B.val (p a))
    omega
  unfold chartRs
  rw [chartIntegral_eq A P hw]
  change ((regularPotential hp 1 - regularPotential hp 0 : ℤ) : ℚ) / 2 = _
  rw [regularPotential_sub_eq]
  rfl

private theorem chartRs_fixedHomotopic {n : ℕ} {p q : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (hq : IsPath q 1) (h : FixedHomotopic p q 1) :
    chartRs p hp = chartRs q hq := by
  obtain ⟨H, hHc, hHs, hH01, hHends⟩ := h
  let arg : I × I → ℝ × ℝ := fun st => (st.1.val, st.2.val)
  have harg : Continuous arg :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hcont : Continuous (H ∘ arg) := continuousOn_univ.mp
    (hHc.comp harg.continuousOn (fun st _ => ⟨st.1.2, st.2.2⟩))
  let F : C(I × I, SymplecticSpace n) :=
    ⟨fun st => ⟨H (arg st), hHs st.1 st.1.2 st.2 st.2.2⟩, hcont.subtype_mk _⟩
  have hrow₀ : chartRow F 0 = (asPath p hp).toContinuousMap :=
    ContinuousMap.ext fun t => Subtype.ext ((hH01 t t.2).1)
  have hrow₁ : chartRow F 1 = (asPath q hq).toContinuousMap :=
    ContinuousMap.ext fun t => Subtype.ext ((hH01 t t.2).2)
  have hl (s : I) : F (s, 0) = F (0, 0) :=
    Subtype.ext ((hHends s s.2).1.trans (hHends 0 unitInterval.zero_mem).1.symm)
  have hr (s : I) : F (s, 1) = F (0, 1) :=
    Subtype.ext ((hHends s s.2).2.trans (hHends 0 unitInterval.zero_mem).2.symm)
  have he := chartIntegral_homotopy (symplecticCharts n) F hl hr
  rw [hrow₀, hrow₁] at he
  simp only [chartRs, he]

private theorem chartRs_zero_of_constant_nullity {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (k : ℕ)
    (hk : ∀ t ∈ Set.Icc (0 : ℝ) 1, Module.finrank ℝ (crossingSpace false (p t)) = k) :
    chartRs p hp = 0 := by
  let A := symplecticCharts n
  let P := (asPath p hp).toContinuousMap
  have hw : ChartPrimitive A P 1 (fun _ => 0) := by
    intro B a b hab _ hcut
    let f : Icc a b → ℤ := fun x => matrixSignature (crossingChart B.val (p x.val.val))
    have hf : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      have he := isLocallyConstant_signature_on_stratum (hp.2 t.val t.val.2) B.2.1 (hcut t.2) B.2.2
      have hcont : Continuous (fun x : Icc a b => p x.val.val) := by
        exact (continuousOn_iff_continuous_domRestrict.1 hp.1).comp continuous_subtype_val
      have ht : Tendsto (fun x : Icc a b => p x.val.val) (𝓝 t)
          (𝓝[{P | IsSymplectic P ∧ (P - B.val).det ≠ 0}] (p t.val.val)) := by
        exact tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt, Eventually.of_forall fun x =>
          ⟨hp.2 x.val x.val.2, hcut x.2⟩⟩
      filter_upwards [ht he] with x hx
      exact hx ((hk x.val x.val.2).trans (hk t.val t.val.2).symm)
    let _ : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have he := hf.apply_eq_of_preconnectedSpace ⟨a, left_mem_Icc.mpr hab⟩ ⟨b, right_mem_Icc.mpr hab⟩
    change A.potential B (P a) = A.potential B (P b) at he
    rw [he, sub_self, sub_self]
  change ((chartIntegral A P : ℤ) : ℚ) / 2 = 0
  rw [chartIntegral_eq A P hw]
  norm_num

private theorem matrixSignature_pos_smul {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) {r : ℝ} (hr : 0 < r) : matrixSignature (r • A) = matrixSignature A := by
  let T : Matrix d d ℝ := Real.sqrt r • 1
  have hT : T.det ≠ 0 := by
    simp [T, (Real.sqrt_pos.2 hr).ne']
  have he : T.transpose * A * T = r • A := by
    simp only [T, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, smul_smul, Real.mul_self_sqrt hr.le]
  rw [← he, matrixSignature_congr_square _ _ hT]

private def shearNilpotent {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : GroupedRealMatrix n :=
  Matrix.fromBlocks 0 B 0 0

private theorem shear_eq_one_add_nilpotent {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    shear B = 1 + shearNilpotent B := by
  rw [shearNilpotent, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  simp [shear]

private theorem shearNilpotent_squared {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    shearNilpotent B * shearNilpotent B = 0 := by
  simp [shearNilpotent, Matrix.fromBlocks_multiply, Matrix.fromBlocks_zero]

private theorem shear_symplectic {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.transpose = B) :
    IsSymplectic (shear B) := by
  simp [IsSymplectic, shear, canonicalJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hB]

private theorem shear_cut_det_ne_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (shear B - (-1 : GroupedRealMatrix n)).det ≠ 0 := by
  have hi : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
    norm_num [Matrix.det_smul]
  rw [sub_neg_eq_add, shear_eq_one_add_nilpotent, add_right_comm, ← two_smul ℝ (1 : GroupedRealMatrix n)]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, shearNilpotent, Matrix.fromBlocks_add]
  simp [Matrix.det_fromBlocks_zero₂₁]

private theorem crossingChart_shear {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    crossingChart (-1) (shear B) = (-1 / 4 : ℝ) • Matrix.fromBlocks 0 0 0 B := by
  let N := shearNilpotent B
  let X : GroupedRealMatrix n := shear B - (-1)
  have hx : X = (2 : ℝ) • (1 : GroupedRealMatrix n) + N := by
    simp only [X, shear_eq_one_add_nilpotent, sub_neg_eq_add, N, two_smul]
    abel
  have hNX : ((1 / 2 : ℝ) • N) * X = N := by
    rw [hx, mul_add, smul_mul_assoc, smul_mul_assoc, shearNilpotent_squared, smul_zero, add_zero,
      mul_smul_comm, mul_one, smul_smul]
    norm_num
  have hi := Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr (shear_cut_det_ne_zero B))
  have hNinv : N * X⁻¹ = (1 / 2 : ℝ) • N := by
    calc
      N * X⁻¹ = ((1 / 2 : ℝ) • N) * X * X⁻¹ := congrArg (· * X⁻¹) hNX.symm
      _ = _ := by rw [mul_assoc, hi, mul_one]
  have hJ : canonicalJ n * N = Matrix.fromBlocks 0 0 0 B := by
    simp [canonicalJ, N, shearNilpotent, Matrix.fromBlocks_multiply]
  have sub_eq_nil : shear B + (-1 : GroupedRealMatrix n) = N := by
    rw [shear_eq_one_add_nilpotent, add_right_comm, add_neg_cancel, zero_add]
  simp only [crossingChart, cayleyAt, add_neg_cancel, zero_mul, mul_zero, sub_zero, sub_eq_nil]
  change (-1 / 2 : ℝ) • (canonicalJ n * (N * X⁻¹)) = _
  rw [hNinv, mul_smul_comm, hJ, smul_smul]
  norm_num

private theorem shearPath_isPath {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.transpose = B) : IsPath (fun t => shear ((-t) • B)) 1 := by
  refine ⟨?_, fun t _ => shear_symplectic (by rw [Matrix.transpose_smul, hB])⟩
  apply Continuous.continuousOn
  exact continuous_const.matrix_fromBlocks (continuous_id.neg.smul continuous_const)
    continuous_const continuous_const

private theorem chartRs_shear {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.transpose = B) :
    chartRs (fun t => shear ((-t) • B)) (shearPath_isPath hB) = (matrixSignature B : ℚ)/2 := by
  let A := symplecticCharts n
  let P := (asPath _ (shearPath_isPath hB)).toContinuousMap
  have hneg : IsSymplectic (-1 : GroupedRealMatrix n) :=
    mem_symplecticGroup.mp (SymplecticGroup.neg_mem (one_mem _))
  have hI : ((1 : GroupedRealMatrix n) - (-1)).det ≠ 0 := by
    rw [show (1 : GroupedRealMatrix n) - (-1) = (2 : ℝ) • (1 : GroupedRealMatrix n) by
      rw [sub_neg_eq_add, two_smul]]
    norm_num [Matrix.det_smul]
  let cut : SymplecticCut n := ⟨-1, hneg, hI⟩
  have ht : MapsTo P (Icc (0 : I) 1) (A.dom cut) := fun t _ => shear_cut_det_ne_zero ((-t.val) • B)
  have hx := chartPrimitive_spec A P cut (show (0 : I) ≤ 1 from zero_le_one) le_rfl ht
  have hformal : chartIntegral A P = matrixSignature (crossingChart (-1) (shear ((-(1 : ℝ)) • B))) -
      matrixSignature (crossingChart (-1) (shear ((-(0 : ℝ)) • B))) := hx
  unfold chartRs
  rw [hformal, crossingChart_shear, crossingChart_shear]
  have hzero : (-1 / 4 : ℝ) • Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 ((-(0 : ℝ)) • B) = 0 := by
    simp [Matrix.fromBlocks_zero]
  have hend : (-1 / 4 : ℝ) • Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 ((-(1 : ℝ)) • B) =
      (1 / 4 : ℝ) • Matrix.fromBlocks 0 0 0 B := by
    have hb : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 ((-(1 : ℝ)) • B) =
        -Matrix.fromBlocks 0 0 0 B := by simp [Matrix.fromBlocks_neg]
    rw [hb, smul_neg, ← neg_smul]
    norm_num
  rw [hzero, matrixSignature_zero, sub_zero, hend, matrixSignature_pos_smul _ (by norm_num),
    matrixSignature_fromBlocks, matrixSignature_zero, zero_add]

end ChartIntegration

section AnalyticApproximation

open Polynomial

/-- An endpoint-preserving polynomial approximation in the C¹ norm on the unit interval.
Approximate the derivative, integrate the approximant, and subtract the linear
endpoint error. -/
private theorem exists_polynomial_near_C1 {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (g x) (Set.Icc 0 1) x)
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ[X], P.eval 0 = f 0 ∧ P.eval 1 = f 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x - f x| < ε ∧ |P.derivative.eval x - g x| < ε := by
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hδ
  let R₀ : ℝ[X] := ∑ n ∈ Q.support, C (Q.coeff n / ((n : ℝ) + 1)) * X ^ (n + 1)
  have hR' : R₀.derivative = Q := by
    have hk (n : ℕ) : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [R₀, derivative_sum, derivative_C_mul_X_pow, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, div_mul_cancel₀ _ (hk _)]
    exact sum_C_mul_X_pow_eq Q
  have hR₀ : R₀.eval 0 = 0 := by simp [R₀, eval_finsetSum]
  let R := R₀ + C (f 0)
  have hR : R.eval 0 = f 0 := by simp [R, hR₀]
  have hRD : R.derivative = Q := by simp [R, hR']
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun y => R.eval y - f y) (Q.eval x - g x) (Set.Icc 0 1) x := by
    exact ((R.hasDerivAt x).hasDerivWithinAt.sub (hf x hx)).congr_deriv (by rw [hRD])
  have herr (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |R.eval x - f x| ≤ δ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun y hy => by simpa [Real.norm_eq_abs] using (hQ y hy).le) (convex_Icc 0 1)
        unitInterval.zero_mem hx
    rw [hR, sub_self, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1] at h
    exact h.trans (mul_le_of_le_one_right hδ.le hx.2)
  let k := f 1 - R.eval 1
  have hk : |k| ≤ δ := by simpa only [k, ← abs_sub_comm] using herr 1 unitInterval.one_mem
  refine ⟨R + C k * X, by simp [hR], ?_, ?_⟩
  · simp [k]
  · intro x hx
    constructor
    · have hl : |k * x| ≤ δ := by rw [abs_mul, abs_of_nonneg hx.1]; exact
        (mul_le_of_le_one_right (abs_nonneg k) hx.2).trans hk
      have h := abs_add_le (R.eval x - f x) (k * x)
      have hEq : R.eval x + k * x - f x = R.eval x - f x + k * x := by ring
      simp only [eval_add, eval_mul, eval_C, eval_X, hEq]
      dsimp [δ] at *
      linarith [herr x hx]
    · have h := abs_add_le (Q.eval x - g x) k
      have hEq : Q.eval x + k - g x = Q.eval x - g x + k := by ring
      simp only [derivative_add, hRD, derivative_C_mul_X, eval_add, eval_C, hEq]
      dsimp [δ] at *
      linarith [hQ x hx]

end AnalyticApproximation

section SymplecticProduct

open QuadraticMap

private def symplecticSumCoords (n m : ℕ) : (Coord n ⊕ Coord m) ≃ Coord (n + m) :=
  (Equiv.sumSumSumComm (Fin n) (Fin n) (Fin m) (Fin m)).trans
    (finSumFinEquiv.sumCongr finSumFinEquiv)

private def symplecticSumHom (n m : ℕ) :
    (GroupedRealMatrix n × GroupedRealMatrix m) →+* GroupedRealMatrix (n + m) :=
  (Matrix.reindexAlgEquiv ℝ ℝ (symplecticSumCoords n m)).toRingEquiv.toRingHom.comp
    { toFun := fun x => Matrix.fromBlocks x.1 0 0 x.2
      map_zero' := Matrix.fromBlocks_zero
      map_one' := Matrix.fromBlocks_one
      map_add' := by intro a b; simp [Matrix.fromBlocks_add]
      map_mul' := by intro a b; simp [Matrix.fromBlocks_multiply] }

private theorem symplecticSumHom_apply {n m : ℕ} (A : GroupedRealMatrix n) (B : GroupedRealMatrix m) :
    symplecticSumHom n m (A, B) = symplecticSum A B := by
  change Matrix.reindex (symplecticSumCoords n m) (symplecticSumCoords n m)
    (Matrix.fromBlocks A 0 0 B) = _
  ext (i | i) (j | j) <;>
    cases hi : (finSumFinEquiv (m := n) (n := m)).symm i <;>
    cases hj : (finSumFinEquiv (m := n) (n := m)).symm j <;>
    simp [symplecticSumCoords, Matrix.reindex_apply, Matrix.submatrix_apply, symplecticSum,
      mergeBlocks, Equiv.sumSumSumComm, hi, hj]

private theorem matrixSignature_reindex {k l : Type*} [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] (e : k ≃ l) (A : Matrix k k ℝ) :
    matrixSignature (Matrix.reindex e e A) = matrixSignature A := by
  rw [matrixSignature_eq, matrixSignature_eq]
  refine quadraticSignature_equiv ⟨{toLinearEquiv := LinearEquiv.funCongrLeft ℝ ℝ e, map_app' := ?_}⟩
  intro v
  change A.toQuadraticForm' (v ∘ e) = (Matrix.reindex e e A).toQuadraticForm' v
  simp only [quadraticMatrix_apply, dotProduct, Matrix.mulVec, Function.comp_apply]
  rw [← e.sum_comp (fun j => v j * ∑ i, Matrix.reindex e e A j i * v i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← e.sum_comp (fun i => Matrix.reindex e e A (e j) i * v i)]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem symplecticSum_matrixSignature {n m : ℕ} (A : GroupedRealMatrix n) (B : GroupedRealMatrix m) :
    matrixSignature (symplecticSum A B) = matrixSignature A + matrixSignature B := by
  rw [← symplecticSumHom_apply]
  change matrixSignature (Matrix.reindex (symplecticSumCoords n m) (symplecticSumCoords n m)
    (Matrix.fromBlocks A 0 0 B)) = _
  rw [matrixSignature_reindex, matrixSignature_fromBlocks]

private theorem symplecticSumHom_det {n m : ℕ} (A : GroupedRealMatrix n) (B : GroupedRealMatrix m) :
    (symplecticSumHom n m (A, B)).det = A.det * B.det := by
  change (Matrix.reindex (symplecticSumCoords n m) (symplecticSumCoords n m)
    (Matrix.fromBlocks A 0 0 B)).det = _
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

private theorem symplecticSumHom_transpose {n m : ℕ} (A : GroupedRealMatrix n) (B : GroupedRealMatrix m) :
    (symplecticSumHom n m (A, B)).transpose = symplecticSumHom n m (A.transpose, B.transpose) := by
  change (Matrix.reindex _ _ (Matrix.fromBlocks A 0 0 B)).transpose = Matrix.reindex _ _ (Matrix.fromBlocks A.transpose 0 0 B.transpose)
  rw [Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero]

private theorem symplecticSumHom_smul {n m : ℕ} (x : ℝ) (A : GroupedRealMatrix n) (B : GroupedRealMatrix m) :
    x • symplecticSumHom n m (A, B) = symplecticSumHom n m (x • A, x • B) := by
  change x • Matrix.reindex _ _ (Matrix.fromBlocks A 0 0 B) = Matrix.reindex _ _ (Matrix.fromBlocks (x • A) 0 0 (x • B))
  let e := Matrix.reindexLinearEquiv ℝ ℝ (symplecticSumCoords n m) (symplecticSumCoords n m)
  change x • e (Matrix.fromBlocks A 0 0 B) = e (Matrix.fromBlocks (x • A) 0 0 (x • B))
  rw [← e.map_smul, Matrix.fromBlocks_smul, smul_zero, smul_zero]

private theorem symplecticSumHom_canonicalJ (n m : ℕ) :
    symplecticSumHom n m (canonicalJ n, canonicalJ m) = canonicalJ (n + m) := by
  rw [symplecticSumHom_apply]
  change Matrix.fromBlocks (mergeBlocks 0 0) (mergeBlocks (-1) (-1)) (mergeBlocks 1 1) (mergeBlocks 0 0) =
    Matrix.fromBlocks (0 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) (-1) 1 0
  have hneg : Matrix.fromBlocks (-1 : Matrix (Fin n) (Fin n) ℝ) 0 0
      (-1 : Matrix (Fin m) (Fin m) ℝ) = -1 := by
    have h := congrArg (fun M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ => -M)
      (@Matrix.fromBlocks_one (Fin n) (Fin m) ℝ _ _ _ _)
    change -Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
      (1 : Matrix (Fin m) (Fin m) ℝ) = -1 at h
    rw [Matrix.fromBlocks_neg, neg_zero, neg_zero] at h
    exact h
  simp [mergeBlocks, hneg, Matrix.fromBlocks_one, Matrix.fromBlocks_zero, Matrix.reindex_apply,
    Matrix.submatrix_neg, Matrix.submatrix_one_equiv]

private theorem symplecticSum_isSymplectic {n m : ℕ} {A : GroupedRealMatrix n} {B : GroupedRealMatrix m}
    (hA : IsSymplectic A) (hB : IsSymplectic B) : IsSymplectic (symplecticSum A B) := by
  rw [← symplecticSumHom_apply]
  unfold IsSymplectic
  rw [symplecticSumHom_transpose, ← symplecticSumHom_canonicalJ, ← map_mul, ← map_mul]
  exact congrArg (symplecticSumHom n m) (Prod.ext hA hB)

private theorem symplecticSumHom_inv {n m : ℕ} {A : GroupedRealMatrix n} {B : GroupedRealMatrix m}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (symplecticSumHom n m (A, B))⁻¹ = symplecticSumHom n m (A⁻¹, B⁻¹) := by
  let P := symplecticSumHom n m (A, B)
  let Q := symplecticSumHom n m (A⁻¹, B⁻¹)
  have hPQ : P * Q = 1 := by
    have h : (A, B) * (A⁻¹, B⁻¹) = 1 := Prod.ext
      (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)) (Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB))
    simp only [P, Q, ← map_mul, h, map_one]
  have hP : P.det ≠ 0 := by rw [symplecticSumHom_det]; exact mul_ne_zero hA hB
  change P⁻¹ = Q
  calc
    P⁻¹ = P⁻¹ * (P * Q) := by rw [hPQ, mul_one]
    _ = Q := by rw [← mul_assoc, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP), one_mul]

private theorem symplecticSumHom_sub {n m : ℕ} (A B : GroupedRealMatrix n) (C D : GroupedRealMatrix m) :
    symplecticSumHom n m (A, C) - symplecticSumHom n m (B, D) = symplecticSumHom n m (A - B, C - D) :=
  (map_sub (symplecticSumHom n m) (A, C) (B, D)).symm

private theorem symplecticSumHom_one_sub {n m : ℕ} (B : GroupedRealMatrix n) (D : GroupedRealMatrix m) :
    1 - symplecticSumHom n m (B, D) = symplecticSumHom n m (1 - B, 1 - D) := by
  rw [← (symplecticSumHom n m).map_one]
  exact symplecticSumHom_sub 1 B 1 D

private theorem cayleyAt_symplecticSum {n m : ℕ} {A B : GroupedRealMatrix n} {C D : GroupedRealMatrix m}
    (hAB : (A - B).det ≠ 0) (hCD : (C - D).det ≠ 0) :
    cayleyAt (symplecticSum B D) (symplecticSum A C) = symplecticSum (cayleyAt B A) (cayleyAt D C) := by
  simp only [cayleyAt, ← symplecticSumHom_apply, ← symplecticSumHom_canonicalJ]
  rw [symplecticSumHom_sub, symplecticSumHom_inv hAB hCD, ← map_add, ← map_mul, ← map_mul]
  rfl

private theorem crossingChart_symplecticSum {n m : ℕ}
    {A B : GroupedRealMatrix n} {C D : GroupedRealMatrix m}
    (hAB : (A - B).det ≠ 0) (hCD : (C - D).det ≠ 0)
    (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0) (hID : ((1 : GroupedRealMatrix m) - D).det ≠ 0) :
    crossingChart (symplecticSum B D) (symplecticSum A C) =
      symplecticSum (crossingChart B A) (crossingChart D C) := by
  unfold crossingChart
  have h1 : (1 : GroupedRealMatrix (n + m)) = symplecticSum 1 1 := by
    rw [← symplecticSumHom_apply]; exact (map_one (symplecticSumHom n m)).symm
  rw [cayleyAt_symplecticSum hAB hCD, h1, cayleyAt_symplecticSum hIB hID]
  simp only [← symplecticSumHom_apply, symplecticSumHom_sub, symplecticSumHom_smul]

private theorem continuous_symplecticSum {n m : ℕ} :
    Continuous (fun x : GroupedRealMatrix n × GroupedRealMatrix m => symplecticSum x.1 x.2) := by
  simp only [← symplecticSumHom_apply]
  change Continuous (fun x : GroupedRealMatrix n × GroupedRealMatrix m => Matrix.reindex
    (symplecticSumCoords n m) (symplecticSumCoords n m) (Matrix.fromBlocks x.1 0 0 x.2))
  simp only [Matrix.reindex_apply]
  exact (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_submatrix _ _

private theorem symplecticSum_isPath {n m : ℕ} {p : ℝ → GroupedRealMatrix n} {q : ℝ → GroupedRealMatrix m}
    (hp : IsPath p 1) (hq : IsPath q 1) : IsPath (fun t => symplecticSum (p t) (q t)) 1 := by
  constructor
  · let f : GroupedRealMatrix n × GroupedRealMatrix m → GroupedRealMatrix (n + m) :=
      fun x => symplecticSum x.1 x.2
    let g : ℝ → GroupedRealMatrix n × GroupedRealMatrix m := fun t => (p t, q t)
    have hf : Continuous f := continuous_symplecticSum
    have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1) := hp.1.prodMk hq.1
    change ContinuousOn (f ∘ g) (Set.Icc (0 : ℝ) 1)
    exact hf.comp_continuousOn hg
  · exact fun t ht => symplecticSum_isSymplectic (hp.2 t ht) (hq.2 t ht)

private theorem chartRs_product {n m : ℕ} {p : ℝ → GroupedRealMatrix n} {q : ℝ → GroupedRealMatrix m}
    (hp : IsPath p 1) (hq : IsPath q 1) :
    chartRs (fun t => symplecticSum (p t) (q t)) (symplecticSum_isPath hp hq) =
      chartRs p hp + chartRs q hq := by
  let P := (asPath p hp).toContinuousMap
  let Q := (asPath q hq).toContinuousMap
  let R := (asPath _ (symplecticSum_isPath hp hq)).toContinuousMap
  let Ap := symplecticCharts n
  let Aq := symplecticCharts m
  let Ar := symplecticCharts (n + m)
  let fp := chartPrimitive Ap P
  let fq := chartPrimitive Aq Q
  let fr := chartPrimitive Ar R
  let U : SymplecticCut n × SymplecticCut m → Set I :=
    fun z => (P ⁻¹' Ap.dom z.1) ∩ (Q ⁻¹' Aq.dom z.2)
  have hUo (z : SymplecticCut n × SymplecticCut m) : IsOpen (U z) :=
    ((Ap.isOpen_dom z.1).preimage P.continuous).inter ((Aq.isOpen_dom z.2).preimage Q.continuous)
  have hUc : univ ⊆ ⋃ z, U z := by
    intro t _
    obtain ⟨B, hB⟩ := Ap.covers (P t)
    obtain ⟨D, hD⟩ := Aq.covers (Q t)
    exact mem_iUnion.mpr ⟨(B, D), hB, hD⟩
  obtain ⟨u, h0, hmono, ⟨M, hM⟩, hu⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hUo hUc
  have hseg (j : ℕ) : fr (u (j + 1)) - fr (u j) =
      (fp (u (j + 1)) - fp (u j)) + (fq (u (j + 1)) - fq (u j)) := by
    obtain ⟨⟨B, D⟩, hsub⟩ := hu j
    let E : SymplecticCut (n + m) := ⟨symplecticSum B.val D.val,
      symplecticSum_isSymplectic B.2.1 D.2.1, by
        rw [← symplecticSumHom_apply, symplecticSumHom_one_sub, symplecticSumHom_det]
        exact mul_ne_zero B.2.2 D.2.2⟩
    have hpB : MapsTo P (Icc (u j) (u (j + 1))) (Ap.dom B) := fun _ ht => (hsub ht).1
    have hqD : MapsTo Q (Icc (u j) (u (j + 1))) (Aq.dom D) := fun _ ht => (hsub ht).2
    have hrE : MapsTo R (Icc (u j) (u (j + 1))) (Ar.dom E) := by
      intro t ht
      change (symplecticSum (p t) (q t) - symplecticSum B.val D.val).det ≠ 0
      rw [← symplecticSumHom_apply, ← symplecticSumHom_apply, symplecticSumHom_sub, symplecticSumHom_det]
      exact mul_ne_zero (hpB ht) (hqD ht)
    have hcomp (t : I) (ht : t ∈ Icc (u j) (u (j + 1))) :
        Ar.potential E (R t) = Ap.potential B (P t) + Aq.potential D (Q t) := by
      change matrixSignature (crossingChart (symplecticSum B.val D.val) (symplecticSum (p t) (q t))) = _
      have hp' : (p t.val - B.val).det ≠ 0 := hpB ht
      have hq' : (q t.val - D.val).det ≠ 0 := hqD ht
      rw [crossingChart_symplecticSum hp' hq' B.2.2 D.2.2, symplecticSum_matrixSignature]
      rfl
    have hmono' : u j ≤ u (j + 1) := hmono (Nat.le_succ j)
    have hb : u (j + 1) ≤ (1 : I) := (u (j + 1)).2.2
    have hP := chartPrimitive_spec Ap P B hmono' hb hpB
    have hQ := chartPrimitive_spec Aq Q D hmono' hb hqD
    have hR := chartPrimitive_spec Ar R E hmono' hb hrE
    rw [hcomp _ (left_mem_Icc.mpr hmono'), hcomp _ (right_mem_Icc.mpr hmono')] at hR
    change fp (u (j + 1)) - fp (u j) = _ at hP
    change fq (u (j + 1)) - fq (u j) = _ at hQ
    change fr (u (j + 1)) - fr (u j) = _ at hR
    omega
  have htot (j : ℕ) : fr (u j) - fr 0 = (fp (u j) - fp 0) + (fq (u j) - fq 0) := by
    induction j with
    | zero => simp [h0]
    | succ j IH =>
      have h := hseg j
      change fr (u (j + 1)) - fr 0 = (fp (u (j + 1)) - fp 0) + (fq (u (j + 1)) - fq 0)
      omega
  have he := htot M
  rw [hM M le_rfl] at he
  change ((fr 1 - fr 0 : ℤ) : ℚ) / 2 = ((fp 1 - fp 0 : ℤ) : ℚ) / 2 + ((fq 1 - fq 0 : ℤ) : ℚ) / 2
  rw [he, Int.cast_add, add_div]

end SymplecticProduct

private def joinedPath {n : ℕ} {p q : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (hq : IsPath q 1) (he : p 1 = q 0) :
    Path (⟨p 0, hp.2 0 unitInterval.zero_mem⟩ : SymplecticSpace n) ⟨q 1, hq.2 1 unitInterval.one_mem⟩ :=
  (asPath p hp).trans ((asPath q hq).cast (Subtype.ext he) rfl)

private theorem joinedPath_eqOn {n : ℕ} {p q : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (hq : IsPath q 1) (he : p 1 = q 0) :
    Set.EqOn (matrixPath (joinedPath hp hq he)) (catenate p q) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  rw [joinedPath, matrixPath_trans]
  by_cases h : t ≤ 1/2
  · simp only [catenate, if_pos h]
    exact matrixPath_asPath hp ⟨by linarith [ht.1], by linarith⟩
  · simp only [catenate, if_neg h]
    rw [matrixPath, Path.extend_apply _ ⟨by linarith [lt_of_not_ge h], by linarith [ht.2]⟩]
    rfl

private theorem catenate_isPath {n : ℕ} {p q : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (hq : IsPath q 1) (he : p 1 = q 0) : IsPath (catenate p q) 1 := by
  have h := matrixPath_isPath (joinedPath hp hq he)
  have hE := joinedPath_eqOn hp hq he
  exact ⟨h.1.congr hE.symm, fun t ht => hE ht ▸ h.2 t ht⟩

private theorem chartRs_catenate {n : ℕ} {p q : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (hq : IsPath q 1) (he : p 1 = q 0) :
    chartRs (catenate p q) (catenate_isPath hp hq he) = chartRs p hp + chartRs q hq := by
  let Q : Path (⟨p 1, hp.2 1 unitInterval.one_mem⟩ : SymplecticSpace n)
      ⟨q 1, hq.2 1 unitInterval.one_mem⟩ := (asPath q hq).cast (Subtype.ext he) rfl
  have h := chartIntegral_trans (symplecticCharts n) (asPath p hp) Q
  have hC : (joinedPath hp hq he).toContinuousMap =
      (asPath (catenate p q) (catenate_isPath hp hq he)).toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    have hx := joinedPath_eqOn hp hq he t.2
    rw [matrixPath, Path.extend_apply _ t.2] at hx
    exact hx
  have hQ : Q.toContinuousMap = (asPath q hq).toContinuousMap := rfl
  change chartIntegral (symplecticCharts n) (joinedPath hp hq he).toContinuousMap = _ at h
  rw [hC, hQ] at h
  simp only [chartRs, h, Int.cast_add, add_div]

private theorem chartRs_eq_robbinSalamon_of_regular_exists {n : ℕ} {p : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (h : ∃ q, IsRegular false q ∧ FixedHomotopic p q 1) :
    chartRs p hp = robbinSalamon p := by
  unfold robbinSalamon regularPathRepresentative
  rw [dif_pos h]
  have hq := Classical.choose_spec h
  rw [← chartRs_eq_regularIndex hq.1]
  exact chartRs_fixedHomotopic hp hq.1.1 hq.2

private theorem robbinSalamon_six_of_regular_representatives
    (hrep : ∀ n, 1 ≤ n → ∀ (p : ℝ → GroupedRealMatrix n), IsPath p 1 →
      ∃ q, IsRegular false q ∧ FixedHomotopic p q 1) :
    RsSixAxioms (fun _ p => robbinSalamon p) := by
  have hchart {n : ℕ} (hn : 1 ≤ n) {p : ℝ → GroupedRealMatrix n} (hp : IsPath p 1) :
      chartRs p hp = robbinSalamon p := chartRs_eq_robbinSalamon_of_regular_exists hp (hrep n hn p hp)
  refine ⟨⟨robbinSalamon_halfInteger, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n hn p q hp hq h
    exact (hchart hn hp).symm.trans ((chartRs_fixedHomotopic hp hq h).trans (hchart hn hq))
  · intro n hn p q hp hq h
    simp only [← hchart hn (catenate_isPath hp hq h), ← hchart hn hp, ← hchart hn hq, chartRs_catenate hp hq h]
  · intro n hn p hp k hk
    exact (hchart hn hp).symm.trans (chartRs_zero_of_constant_nullity hp k hk)
  · intro n m hn hm p q hp hq
    have hnm : 1 ≤ n + m := by omega
    simp only [← hchart hnm (symplecticSum_isPath hp hq), ← hchart hn hp, ← hchart hm hq,
      chartRs_product hp hq]
  · intro n hn S hS hdet
    obtain ⟨hreg, hidx⟩ := exponentialPath_regular_signature hn hS hdet
    exact (hchart hn hreg.1).symm.trans ((chartRs_eq_regularIndex hreg).trans hidx)
  · intro n hn B hB
    exact (hchart hn (shearPath_isPath hB)).symm.trans (chartRs_shear hB)

section LocalRegularization

private def StrictlyPositiveMatrix {d : Type*} [Fintype d] (A : Matrix d d ℝ) : Prop :=
  ∀ v : d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v

private theorem isOpen_strictlyPositiveMatrix {d : Type*} [Fintype d] [DecidableEq d] :
    IsOpen {A : Matrix d d ℝ | StrictlyPositiveMatrix A} := by
  rw [isOpen_iff_mem_nhds]
  intro A hA
  have hpos : (A.toQuadraticForm'.restrict ⊤).PosDef := by
    intro v hv
    have hv' : (v : d → ℝ) ≠ 0 := fun h => hv (Subtype.ext h)
    rw [QuadraticMap.restrict_apply, quadraticMatrix_apply]
    exact hA v hv'
  have hdim : Module.finrank ℝ (d → ℝ) ≤ sigPos A.toQuadraticForm' := by
    rw [← finrank_top]
    exact le_sigPos_of_posDef A.toQuadraticForm' hpos
  have h := eventual_le_sigPos (x := A)
    (Q := fun P : Matrix d d ℝ => P.toQuadraticForm') continuous_quadraticMatrix
  filter_upwards [h] with P hP
  intro v hv
  obtain ⟨L, hL, hpL⟩ := exists_finrank_eq_sigPos_and_posDef P.toQuadraticForm'
  have he : L = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm L.finrank_le (by rw [hL]; exact hdim.trans hP))
  have hL' : v ∈ L := by rw [he]; exact Submodule.mem_top
  have hp := hpL ⟨v, hL'⟩ (fun h => hv (congrArg Subtype.val h))
  rwa [QuadraticMap.restrict_apply, quadraticMatrix_apply] at hp

private theorem strictlyPositiveMatrix_smul_one {d : Type*} [Fintype d] [DecidableEq d]
    {r : ℝ} (hr : 0 < r) : StrictlyPositiveMatrix (r • (1 : Matrix d d ℝ)) := by
  intro v hv
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hnon : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hne : v ⬝ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp hv
  exact mul_pos hr (lt_of_le_of_ne hnon hne.symm)

private theorem analyticAt_matrix_nonsing_inv {d : Type*} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ}
    (hA : A.det ≠ 0) : AnalyticAt ℝ (fun M : Matrix d d ℝ => M⁻¹) A := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
  simpa only [Matrix.nonsing_inv_eq_ringInverse, IsUnit.unit_spec] using (analyticAt_inverse (𝕜 := ℝ) hu.unit)

private theorem analyticAt_uncayleyAt {n : ℕ} (B : GroupedRealMatrix n) {Q : GroupedRealMatrix n}
    (hQ : (Q - canonicalJ n).det ≠ 0) : AnalyticAt ℝ (uncayleyAt B) Q := by
  have hlin : AnalyticAt ℝ (fun M : GroupedRealMatrix n => M - canonicalJ n) Q :=
    analyticAt_id.sub analyticAt_const
  have h := (analyticAt_matrix_nonsing_inv hQ).comp (f := fun M => M - canonicalJ n) hlin
  exact analyticAt_const.add (h.mul analyticAt_const)

private theorem matrix_add_smul_one_det_near_zero {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.transpose = A) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (A + r • (1 : Matrix d d ℝ)).det ≠ 0 := by
  let Q : ℝ → Matrix d d ℝ := fun r => A + r • 1
  have hd : HasDerivAt Q 1 0 := by
    exact (((hasDerivAt_id' (0 : ℝ)).smul_const (1 : Matrix d d ℝ)).const_add A).congr_deriv (one_smul ℝ _)
  have hreg : ∀ v : d → ℝ, Q 0 *ᵥ v = 0 →
      (∀ w : d → ℝ, w ᵥ* Q 0 = 0 → w ⬝ᵥ (1 : Matrix d d ℝ) *ᵥ v = 0) → v = 0 := by
    intro v hv hp
    have hleft : v ᵥ* Q 0 = 0 := by
      have h0 : Q 0 = A := by simp [Q]
      rw [h0, ← hA, Matrix.vecMul_transpose]
      simpa only [h0] using hv
    exact dotProduct_self_eq_zero.mp (by simpa only [Matrix.one_mulVec] using hp v hleft)
  have h := matrix_crossing_isolated (s := univ) hd.hasDerivWithinAt hreg
  have hsub : Ioi (0 : ℝ) ⊆ (univ : Set ℝ) \ {0} :=
    fun t ht => ⟨mem_univ _, ne_of_gt (show 0 < t from ht)⟩
  exact h.filter_mono (nhdsWithin_mono _ hsub)

private theorem continuousAt_cayleyAt {n : ℕ} {B P : GroupedRealMatrix n}
    (hP : (P - B).det ≠ 0) : ContinuousAt (cayleyAt B) P := by
  have h := (continuousAt_crossingChart (B := B) hP).const_smul (-2 : ℝ)
  have he : (fun A => (-2 : ℝ) • crossingChart B A + cayleyAt B 1) = cayleyAt B := by
    funext A
    simp only [crossingChart, smul_smul]
    norm_num
  rw [← he]
  exact h.add continuousAt_const

private theorem fixedHomotopic_of_convex_cayley_chart {n : ℕ} {p q : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (hq : IsPath q 1) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    {B : GroupedRealMatrix n} (hB : IsSymplectic B)
    {W : Set (GroupedRealMatrix n)} (hW : Convex ℝ W)
    (hWdet : ∀ Q ∈ W, (Q - canonicalJ n).det ≠ 0)
    (hpc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (p t - B).det ≠ 0 ∧ cayleyAt B (p t) ∈ W)
    (hqc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (q t - B).det ≠ 0 ∧ cayleyAt B (q t) ∈ W) :
    FixedHomotopic p q 1 := by
  let Ival := Set.Icc (0 : ℝ) 1
  let U : ℝ × ℝ → GroupedRealMatrix n := fun st =>
    AffineMap.lineMap (cayleyAt B (p st.2)) (cayleyAt B (q st.2)) st.1
  let H := uncayleyAt B ∘ U
  have hIn (st : ℝ × ℝ) (hst : st ∈ Ival ×ˢ Ival) : U st ∈ W :=
    hW.lineMap_mem (hpc _ hst.2).2 (hqc _ hst.2).2 hst.1
  have hS (st : ℝ × ℝ) (hst : st ∈ Ival ×ˢ Ival) : (U st).transpose = U st := by
    dsimp only [U]
    rw [AffineMap.lineMap_apply_module, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      cayleyAt_symmetric (hp.2 _ hst.2) hB (hpc _ hst.2).1,
      cayleyAt_symmetric (hq.2 _ hst.2) hB (hqc _ hst.2).1]
  have hCcay : ContinuousOn (cayleyAt B) {P | (P - B).det ≠ 0} :=
    fun _ hP => (continuousAt_cayleyAt hP).continuousWithinAt
  have hU : ContinuousOn U (Ival ×ˢ Ival) := by
    have hP : ContinuousOn (fun x => cayleyAt B (p x)) Ival :=
      hCcay.comp hp.1 (fun x hx => (hpc x hx).1)
    have hQ : ContinuousOn (fun x => cayleyAt B (q x)) Ival :=
      hCcay.comp hq.1 (fun x hx => (hqc x hx).1)
    have h1 : ContinuousOn (fun st : ℝ × ℝ => cayleyAt B (p st.2)) (Ival ×ˢ Ival) :=
      hP.comp continuous_snd.continuousOn (fun _ h => h.2)
    have h2 : ContinuousOn (fun st : ℝ × ℝ => cayleyAt B (q st.2)) (Ival ×ˢ Ival) :=
      hQ.comp continuous_snd.continuousOn (fun _ h => h.2)
    simp only [U, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_fst).continuousOn.smul h1).add (continuous_fst.continuousOn.smul h2)
  have hUc : ContinuousOn (uncayleyAt B) W :=
    fun Q hQ => (analyticAt_uncayleyAt B (hWdet Q hQ)).continuousAt.continuousWithinAt
  refine ⟨H, hUc.comp hU hIn, ?_, ?_, ?_⟩
  · intro s hs t ht
    exact (uncayleyAt_symplectic hB (hS (s, t) ⟨hs, ht⟩) (hWdet _ (hIn (s, t) ⟨hs, ht⟩))).1
  · intro t ht
    exact ⟨by simp [H, U, uncayleyAt_cayleyAt hB (hpc t ht).1],
      by simp [H, U, uncayleyAt_cayleyAt hB (hqc t ht).1]⟩
  · intro s hs
    constructor
    · simp [H, U, ← h0, uncayleyAt_cayleyAt hB (hpc 0 unitInterval.zero_mem).1]
    · simp [H, U, ← h1, uncayleyAt_cayleyAt hB (hpc 1 unitInterval.one_mem).1]

private def chartJet {n : ℕ} (B : GroupedRealMatrix n) (z : GroupedRealMatrix n × GroupedRealMatrix n) :
    GroupedRealMatrix n :=
  canonicalJ n * B * (z.1 - B)⁻¹ * z.2 * (z.1 - B)⁻¹

private def HasDefiniteChartJet {n : ℕ} (z : GroupedRealMatrix n × GroupedRealMatrix n) : Prop :=
  (z.1 - 1).det ≠ 0 ∨ ∃ B : SymplecticCut n, (z.1 - B.val).det ≠ 0 ∧
    (StrictlyPositiveMatrix (chartJet B.val z) ∨ StrictlyPositiveMatrix (-(chartJet B.val z)))

private theorem isOpen_definiteChartJets {n : ℕ} :
    IsOpen {z : GroupedRealMatrix n × GroupedRealMatrix n | HasDefiniteChartJet z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with hn | ⟨B, hB, hsign⟩
  · have hc : Continuous (fun z : GroupedRealMatrix n × GroupedRealMatrix n => (z.1 - 1).det) :=
      (continuous_fst.sub continuous_const).matrix_det
    exact mem_of_superset (hc.continuousAt.eventually_ne hn) fun _ hx => Or.inl hx
  · let b := B.val
    have hS : Continuous (fun z : GroupedRealMatrix n × GroupedRealMatrix n => z.1 - b) :=
      continuous_fst.sub continuous_const
    have h0 : ContinuousAt (fun M : GroupedRealMatrix n => M⁻¹) (z.1 - b) :=
      (analyticAt_matrix_nonsing_inv hB).continuousAt
    have hI : ContinuousAt (fun z : GroupedRealMatrix n × GroupedRealMatrix n => (z.1 - b)⁻¹) z :=
      h0.tendsto.comp (hS.continuousAt (x := z)).tendsto
    have hC : ContinuousAt (chartJet b) z :=
      ((continuousAt_const.mul hI).mul continuous_snd.continuousAt).mul hI
    have hd : ∀ᶠ x in 𝓝 z, (x.1 - b).det ≠ 0 := hS.matrix_det.continuousAt.eventually_ne hB
    rcases hsign with hp | hm
    · have hs : ∀ᶠ x in 𝓝 z, StrictlyPositiveMatrix (chartJet b x) :=
        hC (isOpen_strictlyPositiveMatrix.mem_nhds hp)
      filter_upwards [hd, hs] with x hx hd
      exact Or.inr ⟨B, hx, Or.inl hd⟩
    · have hs : ∀ᶠ x in 𝓝 z, StrictlyPositiveMatrix (-(chartJet b x)) :=
        hC.neg (isOpen_strictlyPositiveMatrix.mem_nhds hm)
      filter_upwards [hd, hs] with x hx hd
      exact Or.inr ⟨B, hx, Or.inr hd⟩

private theorem regular_of_definiteChartJets {n : ℕ} {p V : ℝ → GroupedRealMatrix n}
    (hp : IsPath p 1) (ha : AnalyticOnNhd ℝ p (Set.Icc (0 : ℝ) 1))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt p (V t) (Set.Icc 0 1) t)
    (hJ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDefiniteChartJet (p t, V t)) : IsRegular false p := by
  refine ⟨hp, ha.contDiffOn_of_completeSpace, ?_⟩
  intro t ht v hv hform
  rcases hJ t ht with hn | ⟨B, hAB, hsign⟩
  · have h : crossingSpace false (p t) = ⊥ := not_not.mp (mt crossingSpace_ne_bot_iff.mp hn)
    simpa [h] using hv
  · by_contra hne
    let u := (1 - B.val) *ᵥ v
    have hu : u ≠ 0 := fun h => hne (Matrix.mulVec_injective_of_det_ne_zero B.2.2
      (h.trans (Matrix.mulVec_zero _).symm))
    have hD := (hasDerivWithinAt_crossingChart (hd t ht) hAB).derivWithin (uniqueDiffOn_Icc_zero_one _ ht)
    have hz : u ⬝ᵥ chartJet B.val (p t, V t) *ᵥ u = 0 := by
      have h := crossingChart_derivative_form ht hp (hd t ht).differentiableWithinAt B.2.1 hAB hv hv
      erw [hD, hform v hv] at h
      exact h
    rcases hsign with hpos | hneg
    · exact (hpos u hu).ne' hz
    · have h := hneg u hu
      rw [Matrix.neg_mulVec, dotProduct_neg, hz, neg_zero] at h
      exact lt_irrefl _ h

/-- A compact path of definite jets has a uniform C¹ neighborhood of regular
analytic symplectic paths. -/
private theorem exists_C1_regular_tolerance {n : ℕ} {p V : ℝ → GroupedRealMatrix n}
    (hp : ContinuousOn p (Set.Icc (0 : ℝ) 1)) (hV : ContinuousOn V (Set.Icc (0 : ℝ) 1))
    (hj : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDefiniteChartJet (p t, V t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q D : ℝ → GroupedRealMatrix n), IsPath q 1 →
      AnalyticOnNhd ℝ q (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt q (D t) (Set.Icc 0 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dist (q t, D t) (p t, V t) < δ) → IsRegular false q := by
  let K := (fun t => (p t, V t)) '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hp.prodMk hV)
  have hsub : K ⊆ {z | HasDefiniteChartJet z} := by rintro _ ⟨x, hx, rfl⟩; exact hj x hx
  obtain ⟨δ, hδ, hthin⟩ := hK.exists_thickening_subset_open isOpen_definiteChartJets hsub
  refine ⟨δ, hδ, fun q D hq hqa hqd hl => regular_of_definiteChartJets hq hqa hqd ?_⟩
  intro t ht
  apply hthin
  rw [Metric.mem_thickening_iff]
  exact ⟨(p t, V t), ⟨t, ht, rfl⟩, hl t ht⟩

private structure DefiniteAnalyticFamily (n : ℕ) where
  value : ℝ → GroupedRealMatrix n
  domain : Set ℝ
  isOpen_domain : IsOpen domain
  interval_subset : Set.Icc (0 : ℝ) 1 ⊆ domain
  analytic : AnalyticOnNhd ℝ value domain
  symplectic : ∀ t ∈ domain, IsSymplectic (value t)
  jet : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDefiniteChartJet (value t, deriv value t)

private theorem DefiniteAnalyticFamily.isRegular {n : ℕ} (a : DefiniteAnalyticFamily n) :
    IsRegular false a.value := by
  have ha := a.analytic.mono a.interval_subset
  exact regular_of_definiteChartJets ⟨ha.continuousOn, fun t ht => a.symplectic t (a.interval_subset ht)⟩
    ha (fun t ht => (ha t ht).differentiableAt.hasDerivAt.hasDerivWithinAt) a.jet

private theorem uncayley_hasDefiniteChartJet {n : ℕ} (B : SymplecticCut n)
    {Q : ℝ → GroupedRealMatrix n} {U : Set ℝ} (hU : IsOpen U)
    (hQ : ∀ t ∈ U, (Q t).transpose = Q t ∧ (Q t - canonicalJ n).det ≠ 0)
    {t : ℝ} (ht : t ∈ U) {D : GroupedRealMatrix n} (hd : HasDerivAt Q D t)
    (hj : (Q t - cayleyAt B.val 1).det ≠ 0 ∨ StrictlyPositiveMatrix D ∨ StrictlyPositiveMatrix (-D)) :
    HasDefiniteChartJet (uncayleyAt B.val (Q t), deriv (uncayleyAt B.val ∘ Q) t) := by
  let p := uncayleyAt B.val ∘ Q
  have hpt (x : ℝ) (hx : x ∈ U) := uncayleyAt_symplectic B.2.1 (hQ x hx).1 (hQ x hx).2
  have hchart (x : ℝ) (hx : x ∈ U) : crossingChart B.val (p x) =
      (-1 / 2 : ℝ) • (Q x - cayleyAt B.val 1) := by
    rw [crossingChart, show cayleyAt B.val (p x) = Q x from
      cayleyAt_uncayleyAt B.2.1 (hQ x hx).1 (hQ x hx).2]
  rcases hj with hdet | hpos | hneg
  · apply Or.inl
    intro h
    apply hdet
    change (p t - 1).det = 0 at h
    have hchartdet : (crossingChart B.val (p t)).det = 0 := by
      rw [crossingChart_factor (A := p t) (hpt t ht).2 B.2.2, Matrix.det_mul, Matrix.det_mul]
      change (canonicalJ n * B.val * (p t - B.val)⁻¹).det * (p t - 1).det * _ = 0
      rw [h, mul_zero, zero_mul]
    rw [hchart t ht, Matrix.det_smul] at hchartdet
    exact (mul_eq_zero.mp hchartdet).resolve_left (pow_ne_zero _ (by norm_num))
  all_goals
    have hp : DifferentiableAt ℝ p t :=
      ((analyticAt_uncayleyAt B.val (hQ t ht).2).differentiableAt.comp t hd.differentiableAt)
    have hc : HasDerivAt (fun x => crossingChart B.val (p x)) ((-1 / 2 : ℝ) • D) t := by
      apply hasDerivWithinAt_univ.mp
      apply ((hd.sub_const (c := cayleyAt B.val 1)).const_smul (-1 / 2 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
      · rw [nhdsWithin_univ]
        exact mem_of_superset (hU.mem_nhds ht) fun x hx => hchart x hx
      · exact hchart t ht
    have hfull := hasDerivWithinAt_crossingChart (s := Set.univ) hp.hasDerivAt.hasDerivWithinAt (hpt t ht).2
    have he : chartJet B.val (p t, deriv p t) = (-1 / 2 : ℝ) • D := by
      exact (hasDerivWithinAt_univ.mp hfull).unique hc
    refine Or.inr ⟨B, (hpt t ht).2, ?_⟩
    change StrictlyPositiveMatrix (chartJet B.val (p t, deriv p t)) ∨
      StrictlyPositiveMatrix (-(chartJet B.val (p t, deriv p t)))
    rw [he]
    first
    | right
      intro v hv
      rw [← neg_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by norm_num) (hpos v hv)
    | left
      intro v hv
      rw [show (-1 / 2 : ℝ) • D = (1 / 2 : ℝ) • (-D) by rw [smul_neg, ← neg_smul]; norm_num]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by norm_num) (hneg v hv)

private theorem exists_regular_chart_bridge {n : ℕ} {B A : GroupedRealMatrix n}
    (hB : IsSymplectic B) (hIB : ((1 : GroupedRealMatrix n) - B).det ≠ 0)
    (hA : A.transpose = A) {W : Set (GroupedRealMatrix n)} (hW : IsOpen W) (hAW : A ∈ W)
    (hWdet : ∀ Q ∈ W, (Q - canonicalJ n).det ≠ 0) :
    ∃ U : Set (GroupedRealMatrix n), IsOpen U ∧ A ∈ U ∧ U ⊆ W ∧
      ∀ P ∈ U, ∀ T ∈ U, P.transpose = P → T.transpose = T →
        ∃ Q : ℝ → GroupedRealMatrix n, (∀ t ∈ Set.Icc (0 : ℝ) 1, Q t ∈ W ∧ (Q t).transpose = Q t) ∧
          Q 0 = P ∧ Q 1 = T ∧ ∃ F : DefiniteAnalyticFamily n, F.value = uncayleyAt B ∘ Q := by
  let R := cayleyAt B 1
  have hR : R.transpose = R := cayleyAt_symmetric (by simp [IsSymplectic]) hB hIB
  have hu : (A - R).transpose = A - R := by rw [Matrix.transpose_sub, hA, hR]
  have hg : Continuous (fun r : ℝ => A + r • (1 : GroupedRealMatrix n)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hw : ∀ᶠ r in 𝓝[≥] (0 : ℝ), A + r • (1 : GroupedRealMatrix n) ∈ W :=
    (hg.continuousAt.eventually (show W ∈ 𝓝 (A + (0 : ℝ) • (1 : GroupedRealMatrix n)) by
      simpa using hW.mem_nhds hAW)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hsmall⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hw
  obtain ⟨b, hb, hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (matrix_add_smul_one_det_near_zero hu)
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  let β : ℝ → ℝ := fun t => 4 * r * t * (1 - t)
  have hβ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ β t ∧ β t ≤ r := by
    constructor
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.le) ht.1) (sub_nonneg.mpr ht.2)
    · dsimp only [β]
      nlinarith [mul_nonneg hr.le (sq_nonneg (2 * t - 1))]
  let L : (GroupedRealMatrix n × GroupedRealMatrix n) → ℝ → GroupedRealMatrix n :=
    fun z t => (1 - t) • z.1 + t • z.2 + β t • 1
  let D : (GroupedRealMatrix n × GroupedRealMatrix n) → ℝ → GroupedRealMatrix n :=
    fun z t => z.2 - z.1 + (4 * r * (1 - 2 * t)) • 1
  have hLA (t : ℝ) : L (A, A) t = A + β t • 1 := by
    dsimp only [L, Prod.fst, Prod.snd]
    rw [← add_smul, sub_add_cancel, one_smul]
  have hLjoint : Continuous (fun z : (GroupedRealMatrix n × GroupedRealMatrix n) × ℝ => L z.1 z.2) := by
    dsimp only [L, β]
    fun_prop
  have hDjoint : Continuous (fun z : (GroupedRealMatrix n × GroupedRealMatrix n) × ℝ => D z.1 z.2) := by
    dsimp only [D]
    fun_prop
  have hlenv : ∀ᶠ z in 𝓝 (A, A), ∀ t ∈ Set.Icc (0 : ℝ) 1, L z t ∈ W := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h0 : L (A, A) t ∈ W := by
      rw [hLA]
      exact hsmall ⟨(hβ t ht).1, (hβ t ht).2.trans (min_le_left _ _)⟩
    exact hLjoint.continuousAt.eventually (hW.mem_nhds h0)
  have hmid : ∀ᶠ z in 𝓝 (A, A), ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), (L z t - R).det ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : Continuous (fun z : (GroupedRealMatrix n × GroupedRealMatrix n) × ℝ => (L z.1 z.2 - R).det) :=
      (hLjoint.sub continuous_const).matrix_det
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hβp : 0 < β t := by
      exact mul_pos (mul_pos (mul_pos (by norm_num) hr) (by linarith [ht.1])) (by linarith [ht.2])
    have he : L (A, A) t - R = A - R + β t • 1 := by rw [hLA]; abel
    have h0 : (L (A, A) t - R).det ≠ 0 := by
      rw [he]
      exact hv ⟨hβp, (hβ t ht').2.trans (min_le_right _ _)⟩
    exact hc.continuousAt.eventually_ne h0
  have hleft : ∀ᶠ z in 𝓝 (A, A), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), StrictlyPositiveMatrix (D z t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h0 : StrictlyPositiveMatrix (D (A, A) t) := by
      dsimp only [D, Prod.snd, Prod.fst]
      rw [sub_self, zero_add]
      exact strictlyPositiveMatrix_smul_one (mul_pos (by positivity) (by linarith [ht.2]))
    exact (hDjoint.continuousAt (x := ((A, A), t)))
      ((isOpen_strictlyPositiveMatrix (d := Coord n)).mem_nhds h0)
  have hright : ∀ᶠ z in 𝓝 (A, A), ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, StrictlyPositiveMatrix (-(D z t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h0 : StrictlyPositiveMatrix (-(D (A, A) t)) := by
      dsimp only [D, Prod.snd, Prod.fst]
      rw [sub_self, zero_add, ← neg_smul]
      exact strictlyPositiveMatrix_smul_one (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) (by linarith [ht.1])))
    exact (hDjoint.neg.continuousAt (x := ((A, A), t)))
      ((isOpen_strictlyPositiveMatrix (d := Coord n)).mem_nhds h0)
  have hcut := (hlenv.and (hmid.and (hleft.and hright)))
  obtain ⟨V, U, hVo, hAV, hUo, hAU, hVU⟩ := mem_nhds_prod_iff'.mp hcut
  refine ⟨V ∩ U ∩ W, (hVo.inter hUo).inter hW, ⟨⟨hAV, hAU⟩, hAW⟩, inter_subset_right, ?_⟩
  intro P hP T hT hPs hTs
  obtain ⟨hL, hM, hDL, hDR⟩ := hVU (show (P, T) ∈ V ×ˢ U from ⟨hP.1.1, hT.1.2⟩)
  have hsym (t : ℝ) : (L (P, T) t).transpose = L (P, T) t := by
    simp only [L, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hPs, hTs]
  let U' : Set ℝ := {t | (L (P, T) t - canonicalJ n).det ≠ 0}
  have hLa (t : ℝ) : AnalyticAt ℝ (L (P, T)) t := by
    have hβa : AnalyticAt ℝ β t := by
      exact ((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id))
    exact (((analyticAt_const.sub analyticAt_id).smul analyticAt_const).add
      (analyticAt_id.smul analyticAt_const)).add (hβa.smul analyticAt_const)
  have hU' : IsOpen U' := isOpen_ne.preimage
    (((continuous_iff_continuousAt.mpr fun t => (hLa t).continuousAt).sub continuous_const).matrix_det)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U' := by
    intro t ht
    exact hWdet _ (hL t ht)
  refine ⟨L (P, T), fun t ht => ⟨hL t ht, hsym t⟩, by simp [L, β], by simp [L, β],
    ⟨uncayleyAt B ∘ L (P, T), U', hU', hsub,
      fun t ht => (analyticAt_uncayleyAt B ht).comp (hLa t),
      fun t ht => (uncayleyAt_symplectic hB (hsym t) ht).1, ?_⟩, rfl⟩
  intro t ht
  have hβd : HasDerivAt β (4 * r * (1 - 2 * t)) t := by
    have h := ((hasDerivAt_id t).const_mul (4 * r)).mul ((hasDerivAt_id t).const_sub 1)
    exact h.congr_deriv (by dsimp; ring)
  have hD : HasDerivAt (L (P, T)) (D (P, T) t) t := by
    have h := (((hasDerivAt_id t).const_sub 1).smul_const P).add ((hasDerivAt_id t).smul_const T)
    exact (h.add (hβd.smul_const (1 : GroupedRealMatrix n))).congr_deriv
      (by simp [D, sub_eq_neg_add])
  apply uncayley_hasDefiniteChartJet ⟨B, hB, hIB⟩ hU' (fun x hx => ⟨hsym x, hx⟩) (hsub ht) hD
  rcases le_or_gt t (1 / 4) with h | h
  · exact Or.inr (Or.inl (hDL t ⟨ht.1, h⟩))
  · rcases le_or_gt (3 / 4 : ℝ) t with h' | h'
    · exact Or.inr (Or.inr (hDR t ⟨h', ht.2⟩))
    · exact Or.inl (hM t ⟨h.le, h'.le⟩)

private theorem local_regular_representatives {n : ℕ} (A : GroupedRealMatrix n) (hA : IsSymplectic A) :
    ∃ N : Set (GroupedRealMatrix n), IsOpen N ∧ A ∈ N ∧
      ∀ p : ℝ → GroupedRealMatrix n, IsPath p 1 → MapsTo p (Set.Icc (0 : ℝ) 1) N →
        ∃ q : DefiniteAnalyticFamily n, FixedHomotopic p q.value 1 := by
  obtain ⟨B, hB, hAB, hIB⟩ := exists_common_cut hA
  let C := cayleyAt B A
  have hC : C.transpose = C := cayleyAt_symmetric hA hB hAB
  let V : Set (GroupedRealMatrix n) := {Q | (Q - canonicalJ n).det ≠ 0}
  have hV : IsOpen V := isOpen_ne.preimage ((continuous_id.sub continuous_const).matrix_det)
  have hVC : C ∈ V := exists_cayleyAt_invertible hB hAB
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hVC)
  let W := Metric.ball C r
  have hCW : C ∈ W := Metric.mem_ball_self hr
  have hWdet (Q : GroupedRealMatrix n) (hQ : Q ∈ W) : (Q - canonicalJ n).det ≠ 0 := hR hQ
  obtain ⟨U, hU, hCU, hUW, hbridge⟩ := exists_regular_chart_bridge hB hIB hC Metric.isOpen_ball hCW hWdet
  let N : Set (GroupedRealMatrix n) := {P | (P - B).det ≠ 0 ∧ cayleyAt B P ∈ U}
  have hN : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    intro P hP
    have hC := (continuousAt_cayleyAt hP.1) (hU.mem_nhds hP.2)
    have hD : Continuous (fun P : GroupedRealMatrix n => (P - B).det) :=
      (continuous_id.sub continuous_const).matrix_det
    exact inter_mem (hD.continuousAt.eventually_ne hP.1) hC
  refine ⟨N, hN, ⟨hAB, hCU⟩, ?_⟩
  intro p hp hpN
  have h0 := hpN unitInterval.zero_mem
  have h1 := hpN unitInterval.one_mem
  obtain ⟨Q, hQ, hQ0, hQ1, F, hF⟩ := hbridge _ h0.2 _ h1.2
    (cayleyAt_symmetric (hp.2 0 unitInterval.zero_mem) hB h0.1)
    (cayleyAt_symmetric (hp.2 1 unitInterval.one_mem) hB h1.1)
  let q : ℝ → GroupedRealMatrix n := uncayleyAt B ∘ Q
  have hq0 : q 0 = p 0 := by
    change uncayleyAt B (Q 0) = p 0
    exact (congrArg (uncayleyAt B) hQ0).trans (uncayleyAt_cayleyAt hB h0.1)
  have hq1 : q 1 = p 1 := by
    change uncayleyAt B (Q 1) = p 1
    exact (congrArg (uncayleyAt B) hQ1).trans (uncayleyAt_cayleyAt hB h1.1)
  have hqc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (q t - B).det ≠ 0 ∧ cayleyAt B (q t) ∈ W := by
    have hd := hWdet _ (hQ t ht).1
    refine ⟨(uncayleyAt_symplectic hB (hQ t ht).2 hd).2, ?_⟩
    change cayleyAt B (uncayleyAt B (Q t)) ∈ W
    rw [cayleyAt_uncayleyAt hB (hQ t ht).2 hd]
    exact (hQ t ht).1
  have hpc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (p t - B).det ≠ 0 ∧ cayleyAt B (p t) ∈ W :=
    ⟨(hpN ht).1, hUW (hpN ht).2⟩
  have hreg : IsRegular false q := by simpa only [q, hF] using F.isRegular
  refine ⟨F, ?_⟩
  rw [hF]
  exact fixedHomotopic_of_convex_cayley_chart hp hreg.1 hq0.symm hq1.symm hB
    (convex_ball C r) hWdet hpc hqc

end LocalRegularization

section RegularSubdivision

/-- Sliding the vertices of a finite concatenation preserves the expected path
class, with the two endpoint connectors kept explicit. -/
private theorem concat_homotopic_of_vertex_paths {X : Type*} [TopologicalSpace X]
    {n : ℕ} (a b : Fin (n + 1) → X)
    (P : (j : Fin n) → Path (a j.castSucc) (a j.succ))
    (Q : (j : Fin n) → Path (b j.castSucc) (b j.succ))
    (C : (j : Fin (n + 1)) → Path (a j) (b j))
    (h : ∀ j, ((C j.castSucc).trans (Q j)).Homotopic ((P j).trans (C j.succ))) :
    ((C 0).trans (Path.concat b Q)).Homotopic ((Path.concat a P).trans (C (Fin.last n))) := by
  induction n with
  | zero =>
    rw [Path.concat_zero, Path.concat_zero]
    exact (Path.Homotopic.trans_refl (C 0)).trans (Path.Homotopic.refl_trans (C 0)).symm
  | succ n IH =>
    rw [Path.concat_succ, Path.concat_succ]
    let l := Fin.last n
    let pb := Path.concat (b ∘ Fin.castSucc) (fun k => Q k.castSucc)
    let pa := Path.concat (a ∘ Fin.castSucc) (fun k => P k.castSucc)
    have hh : ((C 0).trans pb).Homotopic (pa.trans (C l.castSucc)) :=
      IH (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (fun k => P k.castSucc) (fun k => Q k.castSucc)
        (fun j => C j.castSucc) (fun j => h j.castSucc)
    exact (Path.Homotopic.trans_assoc (C 0) pb (Q l)).symm.trans
      ((hh.hcomp (Path.Homotopic.refl _)).trans
        ((Path.Homotopic.trans_assoc pa (C l.castSucc) (Q l)).trans
          (((Path.Homotopic.refl pa).hcomp (h l)).trans
            (Path.Homotopic.trans_assoc pa (P l) (C l.succ)).symm)))

/-- A vertex can be moved to the nonfixed locus by a short rotation lying in
any given open neighborhood of that vertex. -/
private theorem exists_nearby_nonfixed_path {n : ℕ} {A : SymplecticSpace n} {U : Set (SymplecticSpace n)}
    (hU : IsOpen U) (hA : A ∈ U) :
    ∃ B : SymplecticSpace n, (B.val - 1).det ≠ 0 ∧ ∃ p : Path A B, ∀ t : I, p t ∈ U := by
  have hp := rotatingPath_regular A.property one_ne_zero
  let p := asPath _ hp.1
  have hp0 : p.extend 0 = A := Subtype.ext (by rw [Path.extend_apply _ unitInterval.zero_mem]; exact rotatingPath_zero _ _)
  have hUn : (p.extend ⁻¹' U) ∈ 𝓝 (0 : ℝ) := p.extend.continuous.continuousAt
    (hU.mem_nhds (show p.extend 0 ∈ U by rw [hp0]; exact hA))
  obtain ⟨b, hb, hUb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hUn)
  have hIso := regular_crossing_isolated hp (t := 0) unitInterval.zero_mem
  have hJ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) (min b 1) := Ioc_mem_nhdsGT (lt_min hb zero_lt_one)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0 := by
    apply nhdsWithin_le_iff.mpr
    exact mem_of_superset hJ fun t ht => ⟨⟨ht.1.le, ht.2.trans (min_le_right _ _)⟩, ne_of_gt ht.1⟩
  obtain ⟨r, hr, hd⟩ := (hJ.and (hIso.filter_mono hle)).exists
  let t : I := ⟨r, hr.1.le, hr.2.trans (min_le_right _ _)⟩
  let q : Path A (p t) := (p.subpath 0 t).cast
    (Subtype.ext (rotatingPath_zero _ _).symm) rfl
  refine ⟨p t, hd, q, ?_⟩
  intro s
  have heq : q s = p.extend (r * s.val) := by
    change p.subpath 0 t s = _
    have h : r * s.val ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1.le s.2.1, (mul_le_of_le_one_right hr.1.le s.2.2).trans t.2.2⟩
    rw [Path.extend_apply _ h]
    change p (Set.Icc.convexComb 0 t s) = _
    congr 1
    apply Subtype.ext
    simp [Set.Icc.coe_convexComb, t, mul_comm]

  rw [heq]
  exact hUb ⟨mul_nonneg hr.1.le s.2.1, (mul_le_of_le_one_right hr.1.le s.2.2).trans
    (hr.2.trans (min_le_left _ _))⟩

private theorem chart_subdivision_with_nonfixed_vertices {n : ℕ} {x y : SymplecticSpace n}
    (p : Path x y) (U : SymplecticSpace n → Set (SymplecticSpace n))
    (ho : ∀ A, IsOpen (U A)) (hc : ∀ A, A ∈ U A) :
    ∃ m : ℕ, ∃ t : Fin (m + 1) → I, ∃ v : Fin (m + 1) → SymplecticSpace n,
      ∃ c : Fin m → SymplecticSpace n, ∃ S : (j : Fin (m + 1)) → Path (p (t j)) (v j),
        t 0 = 0 ∧ t (Fin.last m) = 1 ∧ v 0 = x ∧ v (Fin.last m) = y ∧
        (∀ j, j ≠ 0 → j ≠ Fin.last m → ((v j).val - 1).det ≠ 0) ∧
        (∀ (j : Fin m) (s : Icc (t j.castSucc) (t j.succ)), p s.val ∈ U (c j)) ∧
        (∀ (j : Fin m) (s : I), S j.castSucc s ∈ U (c j) ∧ S j.succ s ∈ U (c j)) ∧
        Monotone t ∧ (∀ s : I, S 0 s = p (t 0)) ∧
        (∀ s : I, S (Fin.last m) s = p (t (Fin.last m))) := by
  classical
  let V : SymplecticSpace n → Set I := fun A => p ⁻¹' U A
  obtain ⟨a, h0, hmono, ⟨M, hM⟩, hpart⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun A => (ho A).preimage p.continuous) (fun t _ => mem_iUnion.mpr ⟨p t, hc (p t)⟩)
  let m := M + 1
  let t : Fin (m + 1) → I := fun i => a i.val
  have ht0 : t 0 = 0 := h0
  have ht1 : t (Fin.last m) = 1 := hM (M + 1) (Nat.le_succ M)
  have htm : Monotone t := fun i j hij => hmono hij
  have hm : 0 < m := Nat.succ_pos M
  have hlast : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h
    have := congrArg Fin.val h
    exact hm.ne' this.symm
  have hpc (j : Fin m) : ∃ A, Icc (t j.castSucc) (t j.succ) ⊆ V A := hpart j.val
  choose c hcover using hpc
  let F (i : Fin (m + 1)) := ⋂ j : Fin m, if i = j.castSucc ∨ i = j.succ then U (c j) else univ
  have hFo (i : Fin (m + 1)) : IsOpen (F i) := by
    apply isOpen_iInter_of_finite
    intro j
    split_ifs <;> simp [ho]
  have hF (i : Fin (m + 1)) : p (t i) ∈ F i := by
    apply mem_iInter.mpr
    intro j
    split_ifs with hij
    · have h := htm (Fin.castSucc_le_succ j)
      rcases hij with rfl | rfl
      · exact hcover j (left_mem_Icc.mpr h)
      · exact hcover j (right_mem_Icc.mpr h)
    · trivial
  have he (i : Fin (m + 1)) : ∃ A : SymplecticSpace n, ∃ S : Path (p (t i)) A,
      (∀ s : I, S s ∈ F i) ∧ (i = 0 → A = x) ∧ (i = Fin.last m → A = y) ∧
        (i ≠ 0 → i ≠ Fin.last m → (A.val - 1).det ≠ 0) ∧
        ((i = 0 ∨ i = Fin.last m) → ∀ s : I, S s = p (t i)) := by
    by_cases hi : i = 0
    · subst i
      refine ⟨p (t 0), Path.refl _, fun _ => hF 0, fun _ => ?_, fun h => (hlast h).elim, fun h => (h rfl).elim, fun _ _ => rfl⟩
      rw [ht0, p.source]
    · by_cases hil : i = Fin.last m
      · subst i
        refine ⟨p (t (Fin.last m)), Path.refl _, fun _ => hF _, fun h => (hi h).elim, fun _ => ?_, fun _ h => (h rfl).elim, fun _ _ => rfl⟩
        rw [ht1, p.target]
      · obtain ⟨A, hA, S, hS⟩ := exists_nearby_nonfixed_path (hFo i) (hF i)
        exact ⟨A, S, hS, fun h => (hi h).elim, fun h => (hil h).elim, fun _ _ => hA, fun h => (h.elim hi hil).elim⟩
  choose v S hS hfirst hfinal hn hend using he
  refine ⟨m, t, v, c, S, ht0, ht1, hfirst 0 rfl, hfinal (Fin.last m) rfl, hn,
    fun j s => hcover j s.2, ?_, htm, hend 0 (Or.inl rfl), hend (Fin.last m) (Or.inr rfl)⟩
  intro j s
  have hL := mem_iInter.mp (hS j.castSucc s) j
  have hR := mem_iInter.mp (hS j.succ s) j
  exact ⟨by simpa using hL, by simpa using hR⟩

private theorem exists_regular_pieces {n : ℕ} {x y : SymplecticSpace n} (p : Path x y) :
    ∃ m : ℕ, ∃ t : Fin (m + 1) → I, ∃ v : Fin (m + 1) → SymplecticSpace n,
      ∃ C : (j : Fin (m + 1)) → Path (p (t j)) (v j),
      ∃ Q : (j : Fin m) → Path (v j.castSucc) (v j.succ),
        t 0 = 0 ∧ t (Fin.last m) = 1 ∧ v 0 = x ∧ v (Fin.last m) = y ∧
        (∀ j, j ≠ 0 → j ≠ Fin.last m → ((v j).val - 1).det ≠ 0) ∧
        (∀ j, ∃ q : DefiniteAnalyticFamily n, Set.EqOn (matrixPath (Q j)) q.value (Set.Icc (0 : ℝ) 1)) ∧
        ((C 0).trans (Path.concat v Q)).Homotopic ((p.subpath (t 0) (t (Fin.last m))).trans (C (Fin.last m))) ∧
        (∀ s : I, C 0 s = p (t 0)) ∧ (∀ s : I, C (Fin.last m) s = p (t (Fin.last m))) := by
  classical
  have hlocal (A : SymplecticSpace n) := local_regular_representatives A.val A.property
  choose N hNo hNA hNreg using hlocal
  let U (A : SymplecticSpace n) : Set (SymplecticSpace n) := Subtype.val ⁻¹' N A
  have hu (A : SymplecticSpace n) : IsOpen (U A) := (hNo A).preimage continuous_subtype_val
  obtain ⟨m, t, v, c, C, ht0, ht1, hv0, hv1, hnv, hpc, hCc, htm, hC0, hC1⟩ :=
    chart_subdivision_with_nonfixed_vertices p U hu hNA
  let P (j : Fin m) := p.subpath (t j.castSucc) (t j.succ)
  have hP (j : Fin m) (s : I) : P j s ∈ U (c j) := by
    let r := Set.Icc.convexComb (t j.castSucc) (t j.succ) s
    have hab := htm (Fin.castSucc_le_succ j)
    have hr : r ∈ Icc (t j.castSucc) (t j.succ) :=
      ⟨Set.Icc.le_convexComb hab s, Set.Icc.convexComb_le hab s⟩
    exact hpc j ⟨r, hr⟩
  have htrans {a b d : SymplecticSpace n} (M : Path a b) (L : Path b d) {W : Set (SymplecticSpace n)}
      (hm : ∀ s : I, M s ∈ W) (hl : ∀ s : I, L s ∈ W) : ∀ s : I, (M.trans L) s ∈ W := by
    intro s
    rw [Path.trans_apply]
    split_ifs
    · exact hm _
    · exact hl _
  let modified (j : Fin m) := (C j.castSucc).symm.trans ((P j).trans (C j.succ))
  have hpiece (j : Fin m) : ∃ Qj : Path (v j.castSucc) (v j.succ),
      (modified j).Homotopic Qj ∧
      ∃ q : DefiniteAnalyticFamily n, Set.EqOn (matrixPath Qj) q.value (Set.Icc (0 : ℝ) 1) := by
    let L := modified j
    have hL : ∀ t : I, L t ∈ U (c j) := htrans _ _
      (fun s => (hCc j (unitInterval.symm s)).1) (htrans _ _ (hP j) (fun s => (hCc j s).2))
    have hL' : MapsTo (matrixPath L) (Set.Icc (0 : ℝ) 1) (N (c j)) := by
      intro s hs
      rw [matrixPath, Path.extend_apply _ hs]
      exact hL ⟨s, hs⟩
    obtain ⟨F, hrel⟩ := hNreg (c j) (matrixPath L) (matrixPath_isPath L) hL'
    let q := F.value
    have hq := F.isRegular
    obtain ⟨h0, h1⟩ := fixedHomotopic_endpoints hrel
    have h := path_homotopic_of_fixedHomotopic (matrixPath_isPath L) hq.1 hrel h0 h1
    have ha : v j.castSucc = ⟨matrixPath L 0, (matrixPath_isPath L).2 0 unitInterval.zero_mem⟩ :=
      Subtype.ext (matrixPath_zero L).symm
    have hb : v j.succ = ⟨matrixPath L 1, (matrixPath_isPath L).2 1 unitInterval.one_mem⟩ :=
      Subtype.ext (matrixPath_one L).symm
    let Qj := ((asPath q hq.1).cast (Subtype.ext h0) (Subtype.ext h1)).cast ha hb
    have he : ((asPath (matrixPath L) (matrixPath_isPath L)).cast ha hb) = L := by
      ext1
      funext s
      apply Subtype.ext
      exact congrArg Subtype.val (Path.extend_apply L s.2)
    have hh := h.pathCast ha hb
    rw [he] at hh
    refine ⟨Qj, hh, F, ?_⟩
    intro s hs
    rw [matrixPath, Path.extend_apply Qj hs]
    rfl
  choose Q hQ hreg using hpiece
  have hdeform (j : Fin m) : ((C j.castSucc).trans (Q j)).Homotopic ((P j).trans (C j.succ)) := by
    have h1 := (Path.Homotopic.refl (C j.castSucc)).hcomp ((hQ j).symm)
    have h2 := (Path.Homotopic.trans_assoc (C j.castSucc) (C j.castSucc).symm ((P j).trans (C j.succ))).symm
    have h3 := (Path.Homotopic.trans_symm (C j.castSucc)).hcomp (Path.Homotopic.refl ((P j).trans (C j.succ)))
    exact h1.trans (h2.trans (h3.trans (Path.Homotopic.refl_trans _)))
  have hconcat := concat_homotopic_of_vertex_paths (p ∘ t) v P Q C hdeform
  have horig := Path.Homotopic.concat_subpath p t
  exact ⟨m, t, v, C, Q, ht0, ht1, hv0, hv1, hnv, hreg,
    hconcat.trans (horig.hcomp (Path.Homotopic.refl _)), hC0, hC1⟩

end RegularSubdivision

section AnalyticControl

open Polynomial

/-- Upgrade a path represented by finitely many C¹ controls in an analytic
symplectic family. Polynomial approximation of the controls preserves the endpoints
and, by the open definite-jet criterion, yields a regular analytic representative. -/
private theorem regular_representative_of_analytic_controls {n : ℕ} {κ : Type*} [Fintype κ]
    {F : (κ → ℝ) → GroupedRealMatrix n} {U : Set (κ → ℝ)} (hU : IsOpen U)
    (hF : AnalyticOnNhd ℝ F U) (hsym : ∀ x ∈ U, IsSymplectic (F x))
    {c D : ℝ → (κ → ℝ)} (hc : ContinuousOn c (Set.Icc (0 : ℝ) 1))
    (hD : ContinuousOn D (Set.Icc (0 : ℝ) 1))
    (hcd : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → HasDerivWithinAt (fun t => c t i) (D t i) (Set.Icc 0 1) t)
    (hcu : MapsTo c (Set.Icc (0 : ℝ) 1) U)
    (hj : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDefiniteChartJet (F (c t), fderiv ℝ F (c t) (D t))) :
    ∃ q, IsRegular false q ∧ FixedHomotopic (F ∘ c) q 1 ∧
      ∃ V : ℝ → GroupedRealMatrix n, (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q (V t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDefiniteChartJet (q t, V t)) := by
  let i := Set.Icc (0 : ℝ) 1
  let η : (κ → ℝ) × (κ → ℝ) → GroupedRealMatrix n × GroupedRealMatrix n :=
    fun z => (F z.1, fderiv ℝ F z.1 z.2)
  let U' : Set ((κ → ℝ) × (κ → ℝ)) := {z | z.1 ∈ U ∧ HasDefiniteChartJet (η z)}
  have ho : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hAt : AnalyticAt ℝ F z.1 := hF _ hz.1
    have hC : ContDiffAt ℝ 1 F z.1 := hAt.contDiffAt
    have hF' : ContinuousAt (fun x => fderiv ℝ F x) z.1 :=
      hC.continuousAt_fderiv (by simp)
    have hη : ContinuousAt η z :=
      (hAt.continuousAt.comp (x := z) continuous_fst.continuousAt).prodMk
        ((hF'.comp (x := z) continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt)
    exact inter_mem ((hU.preimage continuous_fst).mem_nhds hz.1)
      (hη (isOpen_definiteChartJets.mem_nhds hz.2))
  let K := (fun t => (c t, D t)) '' i
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hc.prodMk hD)
  have hsub : K ⊆ U' := by rintro _ ⟨t, ht, rfl⟩; exact ⟨hcu ht, hj t ht⟩
  obtain ⟨δ, hδ, hthin⟩ := hK.exists_thickening_subset_open ho hsub
  have h_pol (j : κ) : ∃ P : ℝ[X], P.eval 0 = c 0 j ∧ P.eval 1 = c 1 j ∧
      ∀ t ∈ i, |P.eval t - c t j| < δ ∧ |P.derivative.eval t - D t j| < δ :=
    exists_polynomial_near_C1 (hcd j) ((continuous_apply j).comp_continuousOn hD) hδ
  choose P h0 h1 hP using h_pol
  let b : ℝ → κ → ℝ := fun t j => (P j).eval t
  let b' : ℝ → κ → ℝ := fun t j => (P j).derivative.eval t
  have hb0 : b 0 = c 0 := funext h0
  have hb1 : b 1 = c 1 := funext h1
  have hbδ (t : ℝ) (ht : t ∈ i) : dist (b t) (c t) < δ := by
    rw [dist_eq_norm, pi_norm_lt_iff hδ]
    exact fun j => by simpa [b, Real.norm_eq_abs, Pi.sub_apply] using (hP j t ht).1
  have hbδ' (t : ℝ) (ht : t ∈ i) : dist (b' t) (D t) < δ := by
    rw [dist_eq_norm, pi_norm_lt_iff hδ]
    exact fun j => by simpa [b', Real.norm_eq_abs, Pi.sub_apply] using (hP j t ht).2
  have hbU (t : ℝ) (ht : t ∈ i) : (b t, b' t) ∈ U' := by
    apply hthin
    rw [Metric.mem_thickening_iff]
    refine ⟨(c t, D t), ⟨t, ht, rfl⟩, ?_⟩
    rw [Prod.dist_eq]
    exact max_lt (hbδ t ht) (hbδ' t ht)
  let q := F ∘ b
  have hb (t : ℝ) : AnalyticAt ℝ b t := by
    apply analyticAt_pi_iff.mpr
    intro j
    exact analyticAt_id.aeval_polynomial (P j)
  have hqa : AnalyticOnNhd ℝ q i := by
    intro t ht
    have hu : b t ∈ U := (hbU t ht).1
    exact (hF _ hu).comp (f := b) (hb t)
  have hqd (t : ℝ) (ht : t ∈ i) : HasDerivAt q (fderiv ℝ F (b t) (b' t)) t := by
    have hbd : HasDerivAt b (b' t) t := hasDerivAt_pi.mpr fun j => (P j).hasDerivAt t
    exact ((hF _ (hbU t ht).1).differentiableAt.hasFDerivAt).comp_hasDerivAt t hbd
  have hjet (t : ℝ) (ht : t ∈ i) := (hbU t ht).2
  refine ⟨q, regular_of_definiteChartJets
    ⟨hqa.continuousOn, fun t ht => hsym _ (hbU t ht).1⟩ hqa (fun t ht => (hqd t ht).hasDerivWithinAt) hjet,
    ?_, _, hqd, hjet⟩
  let L : ℝ × ℝ → (κ → ℝ) := fun st => AffineMap.lineMap (c st.2) (b st.2) st.1
  have hLU (st : ℝ × ℝ) (hst : st ∈ i ×ˢ i) : L st ∈ U := by
    have hh : dist (L st) (c st.2) < δ := by
      rw [dist_eq_norm, show L st - c st.2 = st.1 • (b st.2 - c st.2) by
        change AffineMap.lineMap (c st.2) (b st.2) st.1 - c st.2 = _
        rw [AffineMap.lineMap_apply_module', add_sub_cancel_right], norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hst.1.1, ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg hst.1.2).trans_lt (hbδ st.2 hst.2)
    have hk : (L st, D st.2) ∈ U' := by
      apply hthin
      rw [Metric.mem_thickening_iff]
      exact ⟨(c st.2, D st.2), ⟨st.2, hst.2, rfl⟩, by rw [Prod.dist_eq, dist_self]; exact max_lt hh hδ⟩
    exact hk.1
  have hLc : ContinuousOn L (i ×ˢ i) := by
    have hms : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (i ×ˢ i) i := fun _ h => h.2
    have hc' := hc.comp continuous_snd.continuousOn hms
    have hbC : Continuous b := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
    have hb' : Continuous (fun st : ℝ × ℝ => b st.2) := hbC.comp continuous_snd
    simp only [L, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_fst).continuousOn.smul hc').add (continuous_fst.continuousOn.smul hb'.continuousOn)
  refine ⟨F ∘ L, hF.continuousOn.comp hLc hLU, fun s hs t ht => hsym _ (hLU (s, t) ⟨hs, ht⟩), ?_, ?_⟩
  · intro t ht
    simp [L, q]
  · intro s hs
    simp [L, hb0, hb1]

private def positiveSquare (x : ℝ) : ℝ := (max x 0) ^ 2

private theorem hasDerivAt_positiveSquare (x : ℝ) :
    HasDerivAt positiveSquare (2 * max x 0) x := by
  have hp (y : ℝ) : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
    simpa [id, pow_one] using ((hasDerivAt_id y).fun_pow 2)
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    apply hasDerivWithinAt_univ.mp
    refine (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [positiveSquare, h.le])
    rw [nhdsWithin_univ]
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [positiveSquare, max_eq_right (le_of_lt (show y < 0 from hy))]
  · norm_num only [max_self, mul_zero]
    have hl : HasDerivWithinAt positiveSquare 0 (Iic (0 : ℝ)) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy => by simp [positiveSquare, max_eq_right (show y ≤ 0 from hy)]) (by simp [positiveSquare])
    have hr : HasDerivWithinAt positiveSquare 0 (Ici (0 : ℝ)) 0 := by
      simpa using ((hp 0).hasDerivWithinAt.congr (s := Ici (0 : ℝ))
        (fun y hy => by simp [positiveSquare, max_eq_left (show 0 ≤ y from hy)]) (by simp [positiveSquare]))
    apply hasDerivWithinAt_univ.mp
    simpa [Iic_union_Ici] using hl.union hr
  · rw [max_eq_left h.le]
    apply hasDerivWithinAt_univ.mp
    refine (hp x).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [positiveSquare, h.le])
    rw [nhdsWithin_univ]
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp [positiveSquare, max_eq_left (le_of_lt (show 0 < y from hy))]

private def leftTime (t : ℝ) : ℝ := 1 - positiveSquare (1 - 2 * t)
private def rightTime (t : ℝ) : ℝ := positiveSquare (2 * t - 1)
private def leftSpeed (t : ℝ) : ℝ := 4 * max (1 - 2 * t) 0
private def rightSpeed (t : ℝ) : ℝ := 4 * max (2 * t - 1) 0

private theorem hasDerivAt_leftTime (t : ℝ) : HasDerivAt leftTime (leftSpeed t) t := by
  have h := (hasDerivAt_positiveSquare (1 - 2 * t)).comp t (((hasDerivAt_id t).const_mul 2).const_sub 1)
  exact (h.const_sub 1).congr_deriv (by simp [leftSpeed]; ring)

private theorem hasDerivAt_rightTime (t : ℝ) : HasDerivAt rightTime (rightSpeed t) t := by
  have h := (hasDerivAt_positiveSquare (2 * t - 1)).comp t (((hasDerivAt_id t).const_mul 2).sub_const 1)
  exact h.congr_deriv (by simp [rightSpeed]; ring)

private theorem leftTime_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : leftTime t ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ max (1 - 2 * t) 0 := le_max_right _ _
  have h1 : max (1 - 2 * t) 0 ≤ 1 := max_le (by linarith [ht.1]) zero_le_one
  have hh : max (1 - 2 * t) 0 ^ 2 ≤ 1 := by
    calc _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
         _ = 1 := one_pow 2
  exact ⟨sub_nonneg.mpr hh, by
    change 1 - max (1 - 2 * t) 0 ^ 2 ≤ 1
    linarith [sq_nonneg (max (1 - 2 * t) 0)]⟩

private theorem rightTime_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : rightTime t ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ max (2 * t - 1) 0 := le_max_right _ _
  have h1 : max (2 * t - 1) 0 ≤ 1 := max_le (by linarith [ht.2]) zero_le_one
  exact ⟨sq_nonneg _, by simpa [rightTime, positiveSquare] using pow_le_pow_left₀ h0 h1 2⟩

private theorem leftTime_eq_one {t : ℝ} (ht : 1 / 2 ≤ t) : leftTime t = 1 := by
  simp [leftTime, positiveSquare, max_eq_right (show 1 - 2 * t ≤ 0 by linarith)]

private theorem rightTime_eq_zero {t : ℝ} (ht : t ≤ 1 / 2) : rightTime t = 0 := by
  simp [rightTime, positiveSquare, max_eq_right (show 2 * t - 1 ≤ 0 by linarith)]

@[simp] private theorem leftTime_zero : leftTime 0 = 0 := by norm_num [leftTime, positiveSquare]
@[simp] private theorem leftTime_one : leftTime 1 = 1 := leftTime_eq_one (by norm_num)
@[simp] private theorem rightTime_zero : rightTime 0 = 0 := rightTime_eq_zero (by norm_num)
@[simp] private theorem rightTime_one : rightTime 1 = 1 := by norm_num [rightTime, positiveSquare]

private theorem definiteChartJet_smul {n : ℕ} {A V : GroupedRealMatrix n}
    (h : HasDefiniteChartJet (A, V)) {a : ℝ} (ha : 0 < a) : HasDefiniteChartJet (A, a • V) := by
  rcases h with h | ⟨B, hB, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨B, hB, ?_⟩
    have he : chartJet B.val (A, a • V) = a • chartJet B.val (A, V) := by
      simp [chartJet]
    have hpos {M : GroupedRealMatrix n} (hM : StrictlyPositiveMatrix M) : StrictlyPositiveMatrix (a • M) := by
      intro v hv
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos ha (hM v hv)
    rw [he, ← smul_neg]
    exact h.elim (fun h => Or.inl (hpos h)) (fun h => Or.inr (hpos h))

private structure AnalyticControls (n : ℕ) where
  coordinate : Type
  [finite : Fintype coordinate]
  family : (coordinate → ℝ) → GroupedRealMatrix n
  domain : Set (coordinate → ℝ)
  open_domain : IsOpen domain
  family_analytic : AnalyticOnNhd ℝ family domain
  family_symplectic : ∀ x ∈ domain, IsSymplectic (family x)
  control : ℝ → coordinate → ℝ
  speed : ℝ → coordinate → ℝ
  control_deriv : ∀ t, HasDerivAt control (speed t) t
  speed_continuous : Continuous speed
  in_domain : MapsTo control (Set.Icc (0 : ℝ) 1) domain
  definite : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDefiniteChartJet (family (control t), fderiv ℝ family (control t) (speed t))

attribute [local instance] AnalyticControls.finite

private def AnalyticControls.value {n : ℕ} (A : AnalyticControls n) := A.family ∘ A.control

private theorem AnalyticControls.hasDerivAt_value {n : ℕ} (A : AnalyticControls n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt A.value (fderiv ℝ A.family (A.control t) (A.speed t)) t :=
  (A.family_analytic _ (A.in_domain ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (A.control_deriv t)

private theorem AnalyticControls.isPath {n : ℕ} (A : AnalyticControls n) : IsPath A.value 1 :=
  ⟨A.family_analytic.continuousOn.comp
    (continuous_iff_continuousAt.mpr fun t => (A.control_deriv t).continuousAt).continuousOn A.in_domain,
    fun _t ht => A.family_symplectic _ (A.in_domain ht)⟩

private def DefiniteAnalyticFamily.toControls {n : ℕ} (F : DefiniteAnalyticFamily n) : AnalyticControls n where
  coordinate := Unit
  family x := F.value (x ())
  domain := (fun x => x ()) ⁻¹' F.domain
  open_domain := F.isOpen_domain.preimage (continuous_apply ())
  family_analytic := by
    intro x hx
    let e : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
    change AnalyticAt ℝ (F.value ∘ e) x
    exact (F.analytic (e x) hx).comp (e.analyticAt x)
  family_symplectic x hx := F.symplectic _ hx
  control t _ := t
  speed _ _ := 1
  control_deriv t := hasDerivAt_pi.mpr fun _ => hasDerivAt_id t
  speed_continuous := continuous_const
  in_domain := by
    intro t ht
    exact F.interval_subset ht
  definite := by
    intro t ht
    have hf : AnalyticAt ℝ (fun x : Unit → ℝ => F.value (x ())) (fun _ => t) :=
      (F.analytic t (F.interval_subset ht)).comp ((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).analyticAt _)
    have hc : HasDerivAt (fun (t : ℝ) (_ : Unit) => t) (fun _ => 1) t :=
      hasDerivAt_pi.mpr fun _ => hasDerivAt_id t
    have h := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t hc
    change HasDerivAt F.value _ t at h
    exact Eq.mp (congrArg (fun V => HasDefiniteChartJet (F.value t, V)) h.deriv) (F.jet t ht)

set_option maxHeartbeats 1200000 in
private theorem AnalyticControls.join {n : ℕ} (A B : AnalyticControls n) (v : SymplecticSpace n)
    (ha : A.value 1 = v.val) (hb : B.value 0 = v.val) (hv : (v.val - 1).det ≠ 0) :
    ∃ C : AnalyticControls n,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ 1 / 2 → C.value t = A.value (leftTime t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ t → C.value t = B.value (rightTime t)) := by
  let LA : (A.coordinate ⊕ B.coordinate → ℝ) →L[ℝ] (A.coordinate → ℝ) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (Sum.inl j))
  let LB : (A.coordinate ⊕ B.coordinate → ℝ) →L[ℝ] (B.coordinate → ℝ) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (Sum.inr j))
  let F (x : A.coordinate ⊕ B.coordinate → ℝ) := A.family (LA x) * v.val⁻¹ * B.family (LB x)
  let U := LA ⁻¹' A.domain ∩ LB ⁻¹' B.domain
  let c (t : ℝ) := Sum.elim (A.control (leftTime t)) (B.control (rightTime t))
  let d (t : ℝ) := Sum.elim (leftSpeed t • A.speed (leftTime t)) (rightSpeed t • B.speed (rightTime t))
  have hl : Continuous leftTime := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_leftTime t).continuousAt
  have hr : Continuous rightTime := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_rightTime t).continuousAt
  have hl' : Continuous leftSpeed := by unfold leftSpeed; fun_prop
  have hr' : Continuous rightSpeed := by unfold rightSpeed; fun_prop
  have hd : Continuous d := by
    apply continuous_pi
    intro i
    cases i with
    | inl j => exact (continuous_apply j).comp (hl'.smul (A.speed_continuous.comp hl))
    | inr j => exact (continuous_apply j).comp (hr'.smul (B.speed_continuous.comp hr))
  have hc (t : ℝ) : HasDerivAt c (d t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    cases i with
    | inl j =>
      exact hasDerivAt_pi.mp ((A.control_deriv (leftTime t)).scomp t (hasDerivAt_leftTime t)) j
    | inr j =>
      exact hasDerivAt_pi.mp ((B.control_deriv (rightTime t)).scomp t (hasDerivAt_rightTime t)) j
  have hcu : MapsTo c (Set.Icc (0 : ℝ) 1) U := by
    intro t ht
    exact ⟨A.in_domain (leftTime_mem ht), B.in_domain (rightTime_mem ht)⟩
  have han : AnalyticOnNhd ℝ F U := by
    intro x hx
    exact ((((A.family_analytic _ hx.1).comp (LA.analyticAt x)).mul analyticAt_const).mul
      ((B.family_analytic _ hx.2).comp (LB.analyticAt x)))
  have hsym : ∀ x ∈ U, IsSymplectic (F x) := by
    intro x hx
    let a : Matrix.symplecticGroup (Fin n) ℝ := ⟨_, mem_symplecticGroup.mpr (A.family_symplectic _ hx.1)⟩
    let b : Matrix.symplecticGroup (Fin n) ℝ := ⟨_, mem_symplecticGroup.mpr (B.family_symplectic _ hx.2)⟩
    let w : Matrix.symplecticGroup (Fin n) ℝ := ⟨v.val, mem_symplecticGroup.mpr v.property⟩
    apply mem_symplecticGroup.mp
    have h := (a * w⁻¹ * b).property
    rw [Submonoid.coe_mul, Submonoid.coe_mul, SymplecticGroup.coe_inv'] at h
    exact h
  have hu := SymplecticGroup.symplectic_det (mem_symplecticGroup.mpr v.property)
  have hleft (t : ℝ) (ht : t ≤ 1 / 2) : F (c t) = A.value (leftTime t) := by
    change A.value (leftTime t) * v.val⁻¹ * B.value (rightTime t) = _
    rw [rightTime_eq_zero ht, hb, mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  have hright (t : ℝ) (ht : 1 / 2 ≤ t) : F (c t) = B.value (rightTime t) := by
    change A.value (leftTime t) * v.val⁻¹ * B.value (rightTime t) = _
    rw [leftTime_eq_one ht, ha, Matrix.mul_nonsing_inv _ hu, one_mul]
  refine ⟨⟨A.coordinate ⊕ B.coordinate, F, U,
    (A.open_domain.preimage LA.continuous).inter (B.open_domain.preimage LB.continuous),
    han, hsym, c, d, hc, hd, hcu, ?_⟩, fun t _ => hleft t, fun t _ => hright t⟩
  intro t ht
  have hFull := (han _ (hcu ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hc t)
  rcases lt_trichotomy t (1 / 2) with hlt | hmid | hgt
  · have hDeriv := (A.hasDerivAt_value (leftTime_mem ht)).scomp t (hasDerivAt_leftTime t)
    have heq : F ∘ c =ᶠ[𝓝 t] A.value ∘ leftTime := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact hleft x (show x < 1 / 2 from hx).le
    have hVel := hFull.unique (hasDerivWithinAt_univ.mp (hDeriv.hasDerivWithinAt.congr_of_eventuallyEq
      (by simpa only [nhdsWithin_univ] using heq) (hleft t hlt.le)))
    change HasDefiniteChartJet (F (c t), _)
    rw [hleft t hlt.le]
    apply Eq.mpr (congrArg (fun V => HasDefiniteChartJet (A.value (leftTime t), V)) hVel)
    exact definiteChartJet_smul (A.definite (leftTime t) (leftTime_mem ht))
      (mul_pos (by norm_num) (lt_max_of_lt_left (by linarith)))
  · apply Or.inl
    rw [hleft t hmid.le, leftTime_eq_one hmid.ge, ha]
    exact hv
  · have hDeriv := (B.hasDerivAt_value (rightTime_mem ht)).scomp t (hasDerivAt_rightTime t)
    have heq : F ∘ c =ᶠ[𝓝 t] B.value ∘ rightTime := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact hright x (show 1 / 2 < x from hx).le
    have hVel := hFull.unique (hasDerivWithinAt_univ.mp (hDeriv.hasDerivWithinAt.congr_of_eventuallyEq
      (by simpa only [nhdsWithin_univ] using heq) (hright t hgt.le)))
    change HasDefiniteChartJet (F (c t), _)
    rw [hright t hgt.le]
    apply Eq.mpr (congrArg (fun V => HasDefiniteChartJet (B.value (rightTime t), V)) hVel)
    exact definiteChartJet_smul (B.definite (rightTime t) (rightTime_mem ht))
      (mul_pos (by norm_num) (lt_max_of_lt_left (by linarith)))

private def HasAnalyticControls {n : ℕ} {a b : SymplecticSpace n} (p : Path a b) : Prop :=
  ∃ A : AnalyticControls n, Set.EqOn (matrixPath p) A.value (Set.Icc (0 : ℝ) 1)

private theorem hasAnalyticControls_join {n : ℕ} {a b c : SymplecticSpace n}
    {p : Path a b} {q : Path b c} (hp : HasAnalyticControls p) (hq : HasAnalyticControls q)
    (hb : (b.val - 1).det ≠ 0) :
    ∃ r : Path a c, (p.trans q).Homotopic r ∧ HasAnalyticControls r := by
  obtain ⟨A, hA⟩ := hp
  obtain ⟨B, hB⟩ := hq
  obtain ⟨C, hl, hr⟩ := A.join B b
    (by simpa using (hA unitInterval.one_mem).symm)
    (by simpa using (hB unitInterval.zero_mem).symm) hb
  let s : I → I := fun t => ⟨(leftTime t + rightTime t) / 2,
    ⟨by linarith [(leftTime_mem t.2).1, (rightTime_mem t.2).1],
      by linarith [(leftTime_mem t.2).2, (rightTime_mem t.2).2]⟩⟩
  have hs : Continuous s := by
    apply Continuous.subtype_mk
    have hl' : Continuous leftTime := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_leftTime t).continuousAt
    have hr' : Continuous rightTime := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_rightTime t).continuousAt
    exact ((hl'.add hr').div_const 2).comp continuous_subtype_val
  have h0 : s 0 = 0 := by apply Subtype.ext; norm_num [s]
  have h1 : s 1 = 1 := by apply Subtype.ext; norm_num [s]
  let r := (p.trans q).reparam s hs h0 h1
  refine ⟨r, ⟨Path.Homotopy.reparam _ _ hs h0 h1⟩, C, ?_⟩
  intro t ht
  rw [matrixPath, Path.extend_apply _ ht]
  change ((p.trans q) (s ⟨t, ht⟩)).val = C.value t
  rw [Path.trans_apply]
  by_cases h : t ≤ 1 / 2
  · have hs' : (s ⟨t, ht⟩).val ≤ 1 / 2 := by
      change (leftTime t + rightTime t) / 2 ≤ 1 / 2
      rw [rightTime_eq_zero h, add_zero]
      linarith [(leftTime_mem ht).2]
    rw [dif_pos hs', hl t ht h]
    have he : 2 * (s ⟨t, ht⟩).val = leftTime t := by
      change 2 * ((leftTime t + rightTime t) / 2) = _
      rw [rightTime_eq_zero h, add_zero]
      ring
    have hA' := hA (leftTime_mem ht)
    rw [matrixPath, Path.extend_apply _ (leftTime_mem ht)] at hA'
    rw [← hA']
    exact congrArg (fun i : I => (p i).val) (Subtype.ext he)
  · have h' : 1 / 2 < t := lt_of_not_ge h
    have hs' : ¬ (s ⟨t, ht⟩).val ≤ 1 / 2 := by
      change ¬ (leftTime t + rightTime t) / 2 ≤ 1 / 2
      have hp : 0 < rightTime t := sq_pos_of_pos (lt_max_of_lt_left (by linarith))
      rw [leftTime_eq_one h'.le]
      linarith
    rw [dif_neg hs', hr t ht h'.le]
    have he : 2 * (s ⟨t, ht⟩).val - 1 = rightTime t := by
      change 2 * ((leftTime t + rightTime t) / 2) - 1 = _
      rw [leftTime_eq_one h'.le]
      ring
    have hB' := hB (rightTime_mem ht)
    rw [matrixPath, Path.extend_apply _ (rightTime_mem ht)] at hB'
    rw [← hB']
    exact congrArg (fun i : I => (q i).val) (Subtype.ext he)

private theorem concat_hasAnalyticControls {n m : ℕ}
    (v : Fin (m + 2) → SymplecticSpace n)
    (p : (i : Fin (m + 1)) → Path (v i.castSucc) (v i.succ))
    (hp : ∀ i, HasAnalyticControls (p i))
    (hfixed : ∀ i, i ≠ 0 → i ≠ Fin.last (m + 1) → ((v i).val - 1).det ≠ 0) :
    ∃ q : Path (v 0) (v (Fin.last (m + 1))), (Path.concat v p).Homotopic q ∧ HasAnalyticControls q := by
  induction m with
  | zero =>
    refine ⟨p 0, ?_, hp 0⟩
    rw [Path.concat_succ, Path.concat_zero]
    exact Path.Homotopic.refl_trans _
  | succ m ih =>
    rw [Path.concat_succ]
    let j := Fin.last (m + 1)
    have hj0 : j.castSucc ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      exact (Nat.succ_ne_zero m) this
    have hj1 (i : Fin (m + 2)) : i.castSucc ≠ Fin.last (m + 2) := by
      intro h
      have hh : i.val = m + 2 := congrArg Fin.val h
      exact i.isLt.ne hh
    obtain ⟨q, hq, hq'⟩ := ih (v ∘ Fin.castSucc) (fun i => p i.castSucc) (fun i => hp i.castSucc)
      (fun i hi _ => hfixed i.castSucc (fun h => hi (Fin.castSucc_injective _ h)) (hj1 i))
    obtain ⟨r, hr, hR⟩ := hasAnalyticControls_join hq' (hp j) (hfixed j.castSucc hj0 (hj1 j))
    exact ⟨r, (hq.hcomp (Path.Homotopic.refl _)).trans hr, hR⟩

private theorem exists_definite_regular_representative {n : ℕ} {p : ℝ → GroupedRealMatrix n} (hp : IsPath p 1) :
    ∃ q, IsRegular false q ∧ FixedHomotopic p q 1 ∧
      ∃ V : ℝ → GroupedRealMatrix n, (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q (V t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDefiniteChartJet (q t, V t)) := by
  let P := asPath p hp
  obtain ⟨m, t, v, C, Q, ht0, ht1, hv0, hv1, hnv, hQreg, hconcat, hC0, hC1⟩ := exists_regular_pieces P
  cases m with
  | zero =>
    have he : (0 : I) = 1 := ht0.symm.trans ht1
    exact (zero_ne_one he).elim
  | succ m =>
    have hQ (j : Fin (m + 1)) : HasAnalyticControls (Q j) := by
      obtain ⟨F, hF⟩ := hQreg j
      exact ⟨F.toControls, hF⟩
    obtain ⟨R, hQR, A, hA⟩ := concat_hasAnalyticControls v Q hQ hnv
    have ha : P (t 0) = _ := (congrArg P ht0).trans P.source
    have hb : P (t (Fin.last (m + 1))) = _ := (congrArg P ht1).trans P.target
    have hrefl0 : (C 0).cast ha.symm hv0.symm = Path.refl _ := by
      ext1
      funext s
      exact (hC0 s).trans ha
    have hrefl1 : (C (Fin.last (m + 1))).cast hb.symm hv1.symm = Path.refl _ := by
      ext1
      funext s
      exact (hC1 s).trans hb
    have hP : (P.subpath (t 0) (t (Fin.last (m + 1)))).cast ha.symm hb.symm = P := by
      ext1
      funext s
      change P (Set.Icc.convexComb (t 0) (t (Fin.last (m + 1))) s) = P s
      rw [ht0, ht1]
      exact congrArg P (Subtype.ext (by simp))
    have h := hconcat.pathCast ha.symm hv1.symm
    rw [Path.cast_trans _ _ _ hv0.symm _, Path.cast_trans _ _ _ hb.symm _, hrefl0, hrefl1, hP] at h
    have hPQ := ((Path.Homotopic.trans_refl P).symm.trans h.symm).trans (Path.Homotopic.refl_trans _)
    have hPR := hPQ.trans (hQR.pathCast hv0.symm hv1.symm)
    have hRA : Set.EqOn (matrixPath (R.cast hv0.symm hv1.symm)) A.value (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      simpa only [matrixPath, Path.extend_apply _ ht, Path.cast_coe] using hA ht
    obtain ⟨q, hreg, hAq, V, hV, hjet⟩ := regular_representative_of_analytic_controls A.open_domain
      A.family_analytic A.family_symplectic
      (continuous_iff_continuousAt.mpr fun t => (A.control_deriv t).continuousAt).continuousOn
      A.speed_continuous.continuousOn
      (fun i t _ => (hasDerivAt_pi.mp (A.control_deriv t) i).hasDerivWithinAt) A.in_domain A.definite
    have hMP : FixedHomotopic p (matrixPath P) 1 :=
      eqOn_fixedHomotopic hp (matrixPath_asPath hp).symm
    refine ⟨q, hreg, ?_, V, hV, hjet⟩
    have hPR' := fixedHomotopic_trans hp (matrixPath_isPath P) (matrixPath_isPath (R.cast hv0.symm hv1.symm))
      hMP (fixedHomotopic_matrixPath hPR)
    have hPA := fixedHomotopic_trans hp (matrixPath_isPath (R.cast hv0.symm hv1.symm)) A.isPath hPR'
      (eqOn_fixedHomotopic (matrixPath_isPath _) hRA)
    exact fixedHomotopic_trans hp A.isPath hreg.1 hPA hAq

private theorem robbinSalamon_satisfies_six : RsSixAxioms (fun _ p => robbinSalamon p) :=
  robbinSalamon_six_of_regular_representatives (fun _ _ _ hp => by
    obtain ⟨q, hq, h, -⟩ := exists_definite_regular_representative hp
    exact ⟨q, hq, h⟩)

end AnalyticControl

section FittingCoordinates

open LinearMap

private def planeOmega (u v : ℝ × ℝ) := u.1 * v.2 - u.2 * v.1

private theorem split_symplectic_plane {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {B : LinearMap.BilinForm ℝ M} (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    {x : M} (hx : x ≠ 0) :
    ∃ W : Submodule ℝ M, ∃ e : ((ℝ × ℝ) × W) ≃ₗ[ℝ] M,
      (B.restrict W).Nondegenerate ∧
      ∀ u v, B (e u) (e v) = planeOmega u.1 v.1 + B u.2.val v.2.val := by
  classical
  have hex : ∃ y, B x y ≠ 0 := by
    by_contra! hc
    exact hx (hB.1 x hc)
  obtain ⟨y₀, hy₀⟩ := hex
  let y := (B x y₀)⁻¹ • y₀
  have hxy : B x y = 1 := by simp [y, hy₀]
  have hyx : B y x = -1 := by rw [← hAlt.neg_eq, hxy]
  let s : (ℝ × ℝ) →ₗ[ℝ] M :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight x).coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight y)
  let π : M →ₗ[ℝ] ℝ × ℝ := (B.flip y).prod (B x)
  let W := π.ker
  have hs (v : ℝ × ℝ) : s v = v.1 • x + v.2 • y := rfl
  have hπ (z : M) : π z = (B z y, B x z) := rfl
  have hπs (v : ℝ × ℝ) : π (s v) = v := by
    rw [hs, hπ]
    simp [map_add, hAlt.self_eq_zero, hxy]
  let g : ((ℝ × ℝ) × W) →ₗ[ℝ] M := s.coprod W.subtype
  have hg (v : (ℝ × ℝ) × W) : g v = s v.1 + v.2.val := rfl
  have hW (z : W) : π z.val = 0 := z.property
  have hπg (v : (ℝ × ℝ) × W) : π (g v) = v.1 := by
    rw [hg, map_add, hπs, hW, add_zero]
  have hginj : Function.Injective g := by
    intro u v huv
    have h₁ : u.1 = v.1 := by simpa only [hπg] using congrArg π huv
    have h₂ : u.2 = v.2 := Subtype.ext (add_left_cancel (by simpa only [hg, h₁] using huv))
    exact Prod.ext h₁ h₂
  have hgsurj : Function.Surjective g := by
    intro z
    refine ⟨(π z, ⟨z - s (π z), ?_⟩), ?_⟩
    · change π (z - s (π z)) = 0
      rw [map_sub, hπs, sub_self]
    · change s (π z) + (z - s (π z)) = z
      abel
  let e := LinearEquiv.ofBijective g ⟨hginj, hgsurj⟩
  have hzx (z : W) : B x z.val = 0 := congrArg Prod.snd (hW z)
  have hzy (z : W) : B z.val y = 0 := congrArg Prod.fst (hW z)
  have hcross (u : ℝ × ℝ) (z : W) : B (s u) z.val = 0 := by
    have h : B y z.val = 0 := hAlt.isRefl _ _ (hzy z)
    simp [hs, map_add, hzx z, h]
  have hpair (u v : ℝ × ℝ) : B (s u) (s v) = planeOmega u v := by
    simp [hs, planeOmega, map_add, hAlt.self_eq_zero, hxy, hyx]
    ring
  refine ⟨W, e, ?_, ?_⟩
  · have hsep (z : W) (hz : ∀ w : W, B z.val w.val = 0) : z = 0 := by
      apply Subtype.ext
      apply hB.1
      intro w
      obtain ⟨u, rfl⟩ := hgsurj w
      rw [hg, map_add, hAlt.isRefl _ _ (hcross u.1 z), hz, add_zero]
    exact ⟨hsep, fun z hz => hsep z fun w => hAlt.isRefl _ _ (hz w)⟩
  · intro u v
    change B (g u) (g v) = _
    simp only [hg, map_add, LinearMap.add_apply, hpair, hcross]
    rw [hAlt.isRefl _ _ (hcross v.1 u.2), zero_add, add_zero]

private def pairedOmega {n : ℕ} (u v : Fin n → ℝ × ℝ) :=
  ∑ i, planeOmega (u i) (v i)

private def pairedSuccEquiv (n : ℕ) : (Fin (n + 1) → ℝ × ℝ) ≃ₗ[ℝ]
    (ℝ × ℝ) × (Fin n → ℝ × ℝ) where
  toFun v := (v 0, fun i => v i.succ)
  invFun v := Fin.cases v.1 v.2
  left_inv v := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv v := by ext <;> rfl
  map_add' u v := rfl
  map_smul' r v := rfl

universe u

private theorem paired_coordinates_aux (d : ℕ) :
    ∀ {M : Type u} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
      (B : LinearMap.BilinForm ℝ M), Module.finrank ℝ M = d → B.IsAlt → B.Nondegenerate →
        ∃ n, ∃ e : (Fin n → ℝ × ℝ) ≃ₗ[ℝ] M, ∀ v w, B (e v) (e w) = pairedOmega v w := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M _ _ _ B hdim hAlt hB
    by_cases hd : d = 0
    · letI : Subsingleton M := Module.finrank_zero_iff.mp (hdim.trans hd)
      let e : (Fin 0 → ℝ × ℝ) ≃ₗ[ℝ] M := LinearEquiv.ofSubsingleton _ _
      refine ⟨0, e, ?_⟩
      intro v w
      have hv : e v = 0 := Subsingleton.elim _ _
      simp [pairedOmega, hv]
    · have hx : ∃ x : M, x ≠ 0 := by
        by_contra! he
        letI : Subsingleton M := ⟨fun a b => (he a).trans (he b).symm⟩
        exact hd (hdim.symm.trans (Module.finrank_zero_of_subsingleton))
      obtain ⟨x, hx⟩ := hx
      obtain ⟨W, e, hW, he⟩ := split_symplectic_plane hAlt hB hx
      have hedim := e.finrank_eq
      simp only [Module.finrank_prod, Module.finrank_self] at hedim
      have hw : Module.finrank ℝ W < d := by omega
      have hWAlt : (B.restrict W).IsAlt := fun w => hAlt.self_eq_zero w.val
      obtain ⟨n, f, hf⟩ := ih (Module.finrank ℝ W) hw (B.restrict W) rfl hWAlt hW
      let g := (pairedSuccEquiv n).trans ((LinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr f) |>.trans e
      refine ⟨n+1, g, ?_⟩
      intro v w
      change B (e (v 0, f (fun i => v i.succ))) (e (w 0, f (fun i => w i.succ))) = _
      rw [he]
      change planeOmega (v 0) (w 0) + (B.restrict W) (f (fun i => v i.succ)) (f (fun i => w i.succ)) = _
      rw [hf]
      exact (Fin.sum_univ_succ (fun i => planeOmega (v i) (w i))).symm

private def coordPairEquiv (n : ℕ) : (Coord n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ × ℝ) where
  toFun v i := (v (Sum.inl i), v (Sum.inr i))
  invFun v := Sum.elim (fun i => (v i).1) (fun i => (v i).2)
  left_inv v := funext fun i => Sum.casesOn i (fun _ => rfl) (fun _ => rfl)
  right_inv v := rfl
  map_add' v w := rfl
  map_smul' a v := rfl

private theorem symplectic_coordinates {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (B : LinearMap.BilinForm ℝ M) (hAlt : B.IsAlt) (hB : B.Nondegenerate) :
    ∃ n, ∃ e : (Coord n → ℝ) ≃ₗ[ℝ] M, ∀ v w, B (e v) (e w) = omegaR v w := by
  obtain ⟨n, e, he⟩ := paired_coordinates_aux (Module.finrank ℝ M) B rfl hAlt hB
  exact ⟨n, (coordPairEquiv n).trans e, fun v w => he _ _⟩


private theorem fitting_symplectic {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {B : LinearMap.BilinForm ℝ M} (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (A : M ≃ₗ[ℝ] M) (hA : ∀ x y, B (A x) (A y) = B x y) :
    let N : Module.End ℝ M := (A : Module.End ℝ M) - LinearMap.id
    ∃ k, IsCompl (LinearMap.ker (N ^ k)) (LinearMap.range (N ^ k)) ∧
      (B.restrict (LinearMap.ker (N ^ k))).Nondegenerate ∧
      (B.restrict (LinearMap.range (N ^ k))).Nondegenerate ∧
      (∀ x ∈ LinearMap.ker (N ^ k), ∀ y ∈ LinearMap.range (N ^ k), B x y = 0) ∧
      (∀ x ∈ LinearMap.ker (N ^ k), A x ∈ LinearMap.ker (N ^ k)) ∧
      (∀ x ∈ LinearMap.range (N ^ k), A x ∈ LinearMap.range (N ^ k)) ∧
      (∀ x ∈ LinearMap.range (N ^ k), N x = 0 → x = 0) := by
  classical
  dsimp only
  let a : Module.End ℝ M := A
  let b : Module.End ℝ M := A.symm
  let N : Module.End ℝ M := a - 1
  have ha : Commute a N := (Commute.refl a).sub_right (Commute.one_right a)
  have hb₀ : Commute b a := by
    change b * a = a * b
    ext x
    change A.symm (A x) = A (A.symm x)
    simp
  have hb : Commute b N := hb₀.sub_right (Commute.one_right b)
  have hn (x : M) : N x = A x - x := rfl
  have hpow (j : ℕ) (x : M) : (N ^ j) (N x) = N ((N ^ j) x) :=
    LinearMap.congr_fun ((Commute.refl N).pow_right j).eq.symm x
  have hker (j : ℕ) (x : M) (hx : (N ^ (j + 1)) x = 0) :
      (N ^ j) (A.symm x - x) = 0 := by
    have hr : A.symm x - x = -(A.symm (N x)) := by
      rw [hn, map_sub, A.symm_apply_apply, neg_sub]
    have hc : (N ^ j) (A.symm (N x)) = A.symm ((N ^ j) (N x)) :=
      LinearMap.congr_fun (hb.pow_right j).eq.symm (N x)
    rw [hr, map_neg, hc]
    rw [pow_succ] at hx
    change (N ^ j) (N x) = 0 at hx
    simp [hx]
  have hom (j : ℕ) (x : M) (hx : (N ^ j) x = 0) (y : M) : B x ((N ^ j) y) = 0 := by
    induction j generalizing x y with
    | zero =>
      have he : x = 0 := by simpa using hx
      simp [he]
    | succ j ih =>
      have hx' := hker j x hx
      have he (z : M) : B x (A z) = B (A.symm x) z := by simpa using hA (A.symm x) z
      rw [pow_succ']
      change B x (N ((N ^ j) y)) = 0
      rw [hn, map_sub, he, ← LinearMap.sub_apply, ← map_sub]
      exact ih _ hx' _
  obtain ⟨k, hk, hkn⟩ := (N.eventually_isCompl_ker_pow_range_pow.and
    (eventually_ge_atTop (1 : ℕ))).exists
  let P := LinearMap.ker (N ^ k)
  let Q := LinearMap.range (N ^ k)
  have hpq (x : M) (hx : x ∈ P) (y : M) (hy : y ∈ Q) : B x y = 0 := by
    obtain ⟨z, rfl⟩ := hy
    exact hom k x hx z
  have hpeq : Q = B.orthogonal P := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro y hy
      exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx => hpq x hx y hy
    · rw [LinearMap.BilinForm.finrank_orthogonal hB]
      have hd := Submodule.finrank_sup_add_finrank_inf_eq P Q
      rw [hk.sup_eq_top, hk.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hd
      omega
  have hp : (B.restrict P).Nondegenerate :=
    (B.restrict_nondegenerate_iff_isCompl_orthogonal hAlt.isRefl).mpr (hpeq ▸ hk)
  have hq : (B.restrict Q).Nondegenerate := by
    apply (B.restrict_nondegenerate_iff_isCompl_orthogonal hAlt.isRefl).mpr
    rw [hpeq, B.orthogonal_orthogonal hB hAlt.isRefl]
    exact hpeq ▸ hk.symm
  refine ⟨k, hk, hp, hq, hpq, ?_, ?_, ?_⟩
  · intro x hx
    change (N ^ k) x = 0 at hx
    change (N ^ k) (A x) = 0
    have he : (N ^ k) (A x) = A ((N ^ k) x) := LinearMap.congr_fun (ha.pow_right k).eq.symm x
    rw [he, hx, map_zero]
  · rintro _ ⟨x, rfl⟩
    exact ⟨A x, LinearMap.congr_fun (ha.pow_right k).eq.symm x⟩
  · intro x hx hn
    change N x = 0 at hn
    have he : x ∈ P := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkn)
      change (N ^ (j + 1)) x = 0
      rw [pow_succ]
      change (N ^ j) (N x) = 0
      rw [hn, map_zero]
    have hm : x ∈ P ⊓ Q := ⟨he, hx⟩
    have hc : P ⊓ Q = ⊥ := hk.inf_eq_bot
    rwa [hc, Submodule.mem_bot] at hm


private def omegaBilin (n : ℕ) : LinearMap.BilinForm ℝ (Coord n → ℝ) :=
  Matrix.toBilin' (-(canonicalJ n))

private theorem omegaBilin_apply {n : ℕ} (x y : Coord n → ℝ) : omegaBilin n x y = omegaR x y := by
  rw [omegaBilin, Matrix.toBilin'_apply', Matrix.neg_mulVec, dotProduct_neg, omegaR_dot]

private theorem omegaBilin_alt (n : ℕ) : (omegaBilin n).IsAlt := by
  intro x
  rw [omegaBilin_apply, omegaR]
  exact Finset.sum_eq_zero fun i _ => by ring

private theorem omegaBilin_nondegenerate (n : ℕ) : (omegaBilin n).Nondegenerate := by
  have hs (x : Coord n → ℝ) (hx : ∀ y, omegaBilin n y x = 0) : x = 0 := by
    have h : canonicalJ n *ᵥ x = 0 := by
      ext i
      simpa [omegaBilin, Matrix.toBilin'_apply', single_dotProduct] using hx (Pi.single i 1)
    have hJ : IsUnit (canonicalJ n).det := Matrix.isUnit_det_J (Fin n) ℝ
    exact Matrix.mulVec_injective_of_det_ne_zero (isUnit_iff_ne_zero.mp hJ)
      (h.trans (Matrix.mulVec_zero _).symm)
  exact ⟨fun x hx => hs x fun y => (omegaBilin_alt n).isRefl _ _ (hx y), hs⟩

private theorem omegaR_mulVec_eq_iff {n : ℕ} (A : GroupedRealMatrix n) :
    (∀ x y, omegaR (A *ᵥ x) (A *ᵥ y) = omegaR x y) ↔ IsSymplectic A := by
  have he (x y : Coord n → ℝ) : omegaR (A *ᵥ x) (A *ᵥ y) =
      -(x ⬝ᵥ (A.transpose * canonicalJ n * A) *ᵥ y) := by
    rw [omegaR_dot, ← Matrix.vecMul_transpose A, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  constructor
  · intro h
    change A.transpose * canonicalJ n * A = canonicalJ n
    ext i j
    have hh := h (Pi.single i 1) (Pi.single j 1)
    rw [he, omegaR_dot] at hh
    simpa only [single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply, neg_inj] using hh
  · intro h x y
    rw [he, omegaR_dot, show A.transpose * canonicalJ n * A = canonicalJ n from h]

set_option maxHeartbeats 1500000 in
private theorem exists_omega_fitting_models {n : ℕ} {A : GroupedRealMatrix n} (hA : IsSymplectic A) :
    ∃ m k, ∃ P : GroupedRealMatrix m, ∃ Q : GroupedRealMatrix k,
      ∃ e : ((Coord m → ℝ) × (Coord k → ℝ)) ≃ₗ[ℝ] (Coord n → ℝ),
        IsSymplectic P ∧ IsSymplectic Q ∧ IsNilpotent (P - 1) ∧ (Q - 1).det ≠ 0 ∧
        (∀ x y, omegaR (e x) (e y) = omegaR x.1 y.1 + omegaR x.2 y.2) ∧
        (∀ x, A *ᵥ e x = e (P *ᵥ x.1, Q *ᵥ x.2)) := by
  classical
  let a := Matrix.toLin' A
  have hu : IsUnit A.det := SymplecticGroup.symplectic_det (mem_symplecticGroup.mpr hA)
  let α := (Matrix.toLin'OfInv (M := A) (M' := A⁻¹) (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu)).symm
  have ha (x y : Coord n → ℝ) : omegaBilin n (α x) (α y) = omegaBilin n x y := by
    simp only [omegaBilin_apply]
    exact (omegaR_mulVec_eq_iff A).mpr hA x y
  let N : Module.End ℝ (Coord n → ℝ) := a - 1
  obtain ⟨l, hc, hp, hq, hpq, hAa, hAb, hN⟩ :=
    fitting_symplectic (omegaBilin_alt n) (omegaBilin_nondegenerate n) α ha
  let V := (N ^ l).ker
  let W := (N ^ l).range
  have hV : (omegaBilin n |>.restrict V).IsAlt := fun x => (omegaBilin_alt n).self_eq_zero x.val
  have hW : (omegaBilin n |>.restrict W).IsAlt := fun x => (omegaBilin_alt n).self_eq_zero x.val
  obtain ⟨m, eP, hP⟩ := symplectic_coordinates ((omegaBilin n).restrict V) hV hp
  obtain ⟨k, eQ, hQ⟩ := symplectic_coordinates ((omegaBilin n).restrict W) hW hq
  let E := Submodule.prodEquivOfIsCompl V W hc
  let e := (eP.prodCongr eQ).trans E
  let aP : Module.End ℝ V := a.restrict hAa
  let aQ : Module.End ℝ W := a.restrict hAb
  let P := Matrix.toLinAlgEquiv'.symm (eP.symm.conj aP)
  let Q := Matrix.toLinAlgEquiv'.symm (eQ.symm.conj aQ)
  have heP (x : Coord m → ℝ) : (eP (P *ᵥ x)).val = A *ᵥ (eP x).val := by
    change (eP (Matrix.toLinAlgEquiv' P x)).val = _
    simp only [P, AlgEquiv.apply_symm_apply]
    change (eP (eP.symm (aP (eP x)))).val = _
    rw [eP.apply_symm_apply]
    rfl
  have heQ (x : Coord k → ℝ) : (eQ (Q *ᵥ x)).val = A *ᵥ (eQ x).val := by
    change (eQ (Matrix.toLinAlgEquiv' Q x)).val = _
    simp only [Q, AlgEquiv.apply_symm_apply]
    change (eQ (eQ.symm (aQ (eQ x)))).val = _
    rw [eQ.apply_symm_apply]
    rfl
  have hps : IsSymplectic P := (omegaR_mulVec_eq_iff P).mp fun x y => by
    rw [← hP, ← hP x y]
    change omegaBilin n (eP (P *ᵥ x)).val (eP (P *ᵥ y)).val = omegaBilin n (eP x).val (eP y).val
    rw [heP, heP]
    exact ha _ _
  have hqs : IsSymplectic Q := (omegaR_mulVec_eq_iff Q).mp fun x y => by
    rw [← hQ, ← hQ x y]
    change omegaBilin n (eQ (Q *ᵥ x)).val (eQ (Q *ᵥ y)).val = omegaBilin n (eQ x).val (eQ y).val
    rw [heQ, heQ]
    exact ha _ _
  have hpn : IsNilpotent (P - 1) := by
    have hpow' (j : ℕ) (x : Coord m → ℝ) :
        (eP (((Matrix.toLinAlgEquiv' (P - 1)) ^ j) x)).val = (N ^ j) (eP x).val := by
      induction j generalizing x with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', pow_succ']
        change (eP ((P - 1) *ᵥ (((Matrix.toLinAlgEquiv' (P - 1)) ^ j) x))).val = _
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, Submodule.coe_sub, heP, ih]
        rfl
    refine ⟨l, Matrix.toLinAlgEquiv'.injective ?_⟩
    rw [map_pow, map_zero]
    apply LinearMap.ext
    intro x
    funext i
    have he := hpow' l x
    rw [show (N ^ l) (eP x).val = 0 from (eP x).property] at he
    have hz : (eP (((Matrix.toLinAlgEquiv' (P - 1)) ^ l) x)) = 0 := Subtype.ext he
    exact congrFun (eP.injective (hz.trans (map_zero eP).symm)) i
  have hqn : (Q - 1).det ≠ 0 := by
    apply det_ne_zero_of_mulVec_ker
    intro x hx
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx
    have hh : N (eQ x).val = 0 := by
      change A *ᵥ (eQ x).val - (eQ x).val = 0
      rw [← heQ, hx, sub_self]
    have hz : eQ x = 0 := Subtype.ext (hN _ (eQ x).property hh)
    exact eQ.injective (hz.trans (map_zero eQ).symm)
  refine ⟨m, k, P, Q, e, hps, hqs, hpn, hqn, ?_, ?_⟩
  · intro x y
    have hxy : omegaBilin n (eP x.1).val (eQ y.2).val = 0 := hpq _ (eP x.1).property _ (eQ y.2).property
    have hyx : omegaBilin n (eQ x.2).val (eP y.1).val = 0 :=
      (omegaBilin_alt n).isRefl _ _ (hpq _ (eP y.1).property _ (eQ x.2).property)
    rw [← omegaBilin_apply, ← hP, ← hQ]
    change omegaBilin n ((eP x.1).val + (eQ x.2).val) ((eP y.1).val + (eQ y.2).val) = _
    simp [map_add, hxy, hyx]
  · intro x
    change A *ᵥ ((eP x.1).val + (eQ x.2).val) = (eP (P *ᵥ x.1)).val + (eQ (Q *ᵥ x.2)).val
    rw [Matrix.mulVec_add, heP, heQ]

private def splitGroupedCoords (m k : ℕ) : (Coord (m + k) → ℝ) ≃ₗ[ℝ]
    ((Coord m → ℝ) × (Coord k → ℝ)) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (symplecticSumCoords m k)).trans
    (LinearEquiv.sumPiEquivProdPi ℝ (Coord m) (Coord k) (fun _ => ℝ))

private theorem splitGroupedCoords_omega {m k : ℕ} (x y : Coord (m + k) → ℝ) :
    omegaR x y = omegaR ((splitGroupedCoords m k x).1) ((splitGroupedCoords m k y).1) +
      omegaR ((splitGroupedCoords m k x).2) ((splitGroupedCoords m k y).2) := by
  rw [omegaR, omegaR, omegaR, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  rfl

private theorem splitGroupedCoords_mulVec {m k : ℕ} (P : GroupedRealMatrix m) (Q : GroupedRealMatrix k)
    (x : Coord (m + k) → ℝ) :
    splitGroupedCoords m k ((symplecticSum P Q) *ᵥ x) =
      (P *ᵥ (splitGroupedCoords m k x).1, Q *ᵥ (splitGroupedCoords m k x).2) := by
  let E := symplecticSumCoords m k
  rw [← symplecticSumHom_apply]
  change splitGroupedCoords m k ((Matrix.reindex E E (Matrix.fromBlocks P 0 0 Q)) *ᵥ x) = _
  have h := LinearMap.congr_fun (Matrix.toLin'_reindex E E (Matrix.fromBlocks P 0 0 Q)) x
  change (Matrix.reindex E E (Matrix.fromBlocks P 0 0 Q)) *ᵥ x =
    (fun i => (Matrix.fromBlocks P 0 0 Q *ᵥ (x ∘ E)) (E.symm i)) at h
  rw [h]
  ext i
  · change (Matrix.fromBlocks P 0 0 Q *ᵥ (x ∘ E)) (E.symm (E (Sum.inl i))) = _
    rw [E.symm_apply_apply]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, splitGroupedCoords, E]
  · change (Matrix.fromBlocks P 0 0 Q *ᵥ (x ∘ E)) (E.symm (E (Sum.inr i))) = _
    rw [E.symm_apply_apply]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, splitGroupedCoords, E]

private theorem exists_fitting_symplectic_conjugacy {n : ℕ} {A : GroupedRealMatrix n} (hA : IsSymplectic A) :
    ∃ m k, ∃ h : m + k = n, ∃ P : GroupedRealMatrix m, ∃ Q : GroupedRealMatrix k,
      ∃ T : GroupedRealMatrix n, IsSymplectic T ∧ IsSymplectic P ∧ IsSymplectic Q ∧
        IsNilpotent (P - 1) ∧ (Q - 1).det ≠ 0 ∧
        A = T * (cast (congrArg GroupedRealMatrix h) (symplecticSum P Q)) * T⁻¹ := by
  classical
  obtain ⟨m, k, P, Q, e, hp, hq, hpn, hqn, he, hcom⟩ := exists_omega_fitting_models hA
  have hdim := e.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hdim
  have hk : m + k = n := by omega
  subst n
  let eT := (splitGroupedCoords m k).trans e
  let T := Matrix.toLinAlgEquiv'.symm (eT : Module.End ℝ (Coord (m + k) → ℝ))
  have ht (x : Coord (m + k) → ℝ) : T *ᵥ x = eT x := by
    change Matrix.toLinAlgEquiv' T x = _
    simp [T]
  have hTs := (omegaR_mulVec_eq_iff T).mp fun x y => by
    rw [ht, ht]
    exact (he _ _).trans (splitGroupedCoords_omega _ _).symm
  refine ⟨m, k, rfl, P, Q, T, hTs, hp, hq, hpn, hqn, ?_⟩
  have hAT : A * T = T * symplecticSum P Q := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ht]
    change A *ᵥ e (splitGroupedCoords m k x) = e (splitGroupedCoords m k (symplecticSum P Q *ᵥ x))
    rw [splitGroupedCoords_mulVec]
    exact hcom _
  have hU := SymplecticGroup.symplectic_det (mem_symplecticGroup.mpr hTs)
  change A = T * symplecticSum P Q * T⁻¹
  rw [← hAT, mul_assoc, Matrix.mul_nonsing_inv _ hU, mul_one]

end FittingCoordinates

section UniquenessLocal

open QuadraticForm QuadraticMap

private theorem sigPos_add_radical_le_of_positive_difference
    {d : Type*} [Fintype d] [DecidableEq d] {X Y : Matrix d d ℝ}
    (h : StrictlyPositiveMatrix (Y - X)) :
    sigPos X.toQuadraticForm' + Module.finrank ℝ X.toQuadraticForm'.radical ≤ sigPos Y.toQuadraticForm' := by
  let P := X.toQuadraticForm'
  let Q := Y.toQuadraticForm'
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef P
  have hdis : Disjoint V P.radical := by
    apply Submodule.disjoint_def.mpr
    intro v hv hr
    by_contra hn
    exact (hpos (⟨v, hv⟩ : V) (by simpa using hn)).ne' (mem_radical_iff'.mp hr).1
  have hsum : Module.finrank ℝ (V ⊔ P.radical : Submodule ℝ (d → ℝ)) =
      sigPos P + Module.finrank ℝ P.radical := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq V P.radical
    rwa [hdis.eq_bot, finrank_bot, add_zero, hV] at he
  rw [← hsum]
  apply (sigPos_isGreatest Q).2
  refine ⟨V ⊔ P.radical, rfl, ?_⟩
  intro v hv
  have hv' : (v : d → ℝ) ≠ 0 := by simpa using hv
  have hn : 0 ≤ P v.val := by
    obtain ⟨u, hu, w, hw, huv⟩ := Submodule.mem_sup.mp v.property
    rw [← huv, add_comm u w, (mem_radical_iff'.mp hw).2 u]
    by_cases h0 : u = 0
    · simp [h0]
    · exact (hpos (⟨u, hu⟩ : V) (by simpa using h0)).le
  have hd := h v.val hv'
  rw [Matrix.sub_mulVec, dotProduct_sub] at hd
  have hd' : 0 < Q v.val - P v.val := by
    simpa only [Q, P, quadraticMatrix_apply] using hd
  exact lt_of_le_of_lt hn (sub_pos.mp hd')

/-- Locally on a fixed-nullity stratum, a strictly positive increment
produces a nonsingular symmetric matrix. -/
private theorem exists_positive_increment_neighborhood
    {d : Type*} [Fintype d] [DecidableEq d] {K : Matrix d d ℝ} :
    ∃ U : Set (Matrix d d ℝ), IsOpen U ∧ K ∈ U ∧
      ∀ X ∈ U, ∀ Y ∈ U, Y.transpose = Y →
        Module.finrank ℝ X.toQuadraticForm'.radical = Module.finrank ℝ K.toQuadraticForm'.radical →
        StrictlyPositiveMatrix (Y - X) → Y.det ≠ 0 := by
  have hp := eventual_eq_inertia_of_radical_finrank (x := K) (Q := Matrix.toQuadraticForm') continuous_quadraticMatrix
  have hn := eventual_le_sigPos (x := K) (Q := fun M : Matrix d d ℝ => -M.toQuadraticForm') continuous_quadraticMatrix.neg
  obtain ⟨U, hU, ho, hK⟩ := mem_nhds_iff.mp (hp.and hn)
  refine ⟨U, ho, hK, fun X hX Y hY hs hr hP => ?_⟩
  have hpX := ((hU hX).1 hr).1
  have hnY : sigNeg K.toQuadraticForm' ≤ sigNeg Y.toQuadraticForm' := (hU hY).2
  have hb := sigPos_add_radical_le_of_positive_difference hP
  rw [hpX, hr] at hb
  have hk := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := K.toQuadraticForm')
  have hy := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Y.toQuadraticForm')
  have hg : Module.finrank ℝ Y.toQuadraticForm'.radical = 0 := by omega
  rw [matrixQuadratic_radical hs, Submodule.finrank_eq_zero] at hg
  rw [ne_eq, ← LinearMap.det_toLin', LinearMap.det_eq_zero_iff_ker_ne_bot]
  exact not_not.mpr hg

private theorem rotation_chart_positive_at_source {n : ℕ} {A : GroupedRealMatrix n}
    (hA : IsSymplectic A) (B : SymplecticCut n) (hcut : (A - B.val).det ≠ 0) :
    ∃ V, HasDerivAt (cayleyAt B.val ∘ rotatingPath A (-1)) V 0 ∧ StrictlyPositiveMatrix V := by
  let J := canonicalJ n
  let D := A - B.val
  have hB : B.val.transpose * J * B.val = J := B.2.1
  have hAJ : A.transpose * J * A = J := hA
  have hJ : J * J = -(1 : GroupedRealMatrix n) := Matrix.J_squared _ _
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr hcut
  have hU : IsUnit D.transpose.det := by simpa using hu
  have hD : D.transpose * (J * B.val) = -(A.transpose * J * D) := by
    simp only [D, Matrix.transpose_sub, sub_mul, mul_sub, ← mul_assoc, hB, hAJ, neg_sub]
  have haux : J * B.val * D⁻¹ * A * J * D⁻¹ = D.transpose⁻¹ * D⁻¹ := by
    have hh : D.transpose * (J * B.val * D⁻¹ * A * J * D⁻¹) = D⁻¹ := by
      calc
        _ = (D.transpose * (J * B.val)) * D⁻¹ * A * J * D⁻¹ := by noncomm_ring
        _ = D⁻¹ := by
          rw [hD]
          simp only [neg_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
          rw [← mul_assoc A.transpose, ← mul_assoc (A.transpose * J), hAJ, ← mul_assoc, hJ]
          simp
    calc
      _ = D.transpose⁻¹ * (D.transpose * (J * B.val * D⁻¹ * A * J * D⁻¹)) := by
        rw [← mul_assoc, Matrix.nonsing_inv_mul _ hU, one_mul]
      _ = _ := by rw [hh]
  have hrot : HasDerivAt (rotatingPath A (-1)) (-(A * J)) 0 := by
    have hh := (exponentialPath_hasDerivAt ((-1 : ℝ) • (1 : GroupedRealMatrix n)) 0).const_mul A
    have hi : jMatrix n * ((-1 : ℝ) • (1 : GroupedRealMatrix n)) = -J := by
      rw [mul_smul_comm, mul_one, neg_one_smul, jMatrix_eq]
    exact hh.congr_deriv (by simp only [exponentialPath_zero, one_mul, hi, mul_neg])
  have hcd := hasDerivWithinAt_crossingChart (B := B.val) (s := univ) hrot.hasDerivWithinAt
    (by simpa [rotatingPath_zero] using hcut)
  have he : HasDerivAt (crossingChart B.val ∘ rotatingPath A (-1)) (-(D.transpose⁻¹ * D⁻¹)) 0 := by
    apply (hasDerivWithinAt_univ.mp hcd).congr_deriv
    rw [rotatingPath_zero]
    change J * B.val * D⁻¹ * -(A * J) * D⁻¹ = _
    rw [mul_neg, neg_mul, ← mul_assoc, haux]
  have hQ : HasDerivAt (cayleyAt B.val ∘ rotatingPath A (-1)) ((2 : ℝ) • (D.transpose⁻¹ * D⁻¹)) 0 := by
    have hfun : cayleyAt B.val ∘ rotatingPath A (-1) =
        fun x => (-2 : ℝ) • crossingChart B.val (rotatingPath A (-1) x) + cayleyAt B.val 1 := by
      funext t
      simp only [Function.comp_apply, crossingChart, smul_smul]
      norm_num
    rw [hfun]
    exact ((he.const_smul (-2 : ℝ)).add_const (cayleyAt B.val 1)).congr_deriv (by simp)
  refine ⟨_, hQ, fun v hv => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.transpose_nonsing_inv,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  have hnv : D⁻¹ *ᵥ v ≠ 0 := fun h => hv (Matrix.mulVec_injective_of_det_ne_zero
    (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det D hu)) (h.trans (Matrix.mulVec_zero _).symm))
  have hne : D⁻¹ *ᵥ v ⬝ᵥ D⁻¹ *ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp hnv
  exact mul_pos (by norm_num) (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) hne.symm)

end UniquenessLocal

section SymplecticConnected

private def realUnitaryMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : GroupedRealMatrix n :=
  Matrix.fromBlocks (fun i j => (A i j).re) (fun i j => -(A i j).im)
    (fun i j => (A i j).im) (fun i j => (A i j).re)

private theorem complexActionMatrix_realUnitaryMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    complexActionMatrix (realUnitaryMatrix A) = A := by
  ext i j
  change (↑(A i j).re : ℂ) + Complex.I * ↑(A i j).im = A i j
  simpa only [mul_comm Complex.I] using Complex.re_add_im (A i j)

private def realUnitary {n : ℕ} (A : ComplexUnitary n) : UnitarySpace n :=
  ⟨realUnitaryMatrix A.val, (complex_linearity_blocks _ _ _ _).1.mpr ⟨rfl, by
    ext i j
    exact (neg_neg (A.val i j).im).symm⟩,
    by rw [complexActionMatrix_realUnitaryMatrix]; exact A.property⟩

private theorem realUnitary_continuous {n : ℕ} : Continuous (realUnitary (n := n)) := by
  apply Continuous.subtype_mk
  change Continuous fun A : ComplexUnitary n => realUnitaryMatrix A.val
  unfold realUnitaryMatrix
  have hr : Continuous fun A : ComplexUnitary n => (fun i j => (A.val i j).re) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Complex.continuous_re.comp ((continuous_apply_apply i j).comp continuous_subtype_val)
  have hi : Continuous fun A : ComplexUnitary n => (fun i j => (A.val i j).im) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Complex.continuous_im.comp ((continuous_apply_apply i j).comp continuous_subtype_val)
  exact hr.matrix_fromBlocks hi.neg hi hr

private theorem realUnitary_surjective {n : ℕ} : Function.Surjective (realUnitary (n := n)) := by
  intro A
  refine ⟨⟨complexActionMatrix A.val, A.property.2⟩, Subtype.ext ?_⟩
  have h := (complex_linearity_blocks A.val.toBlocks₁₁ A.val.toBlocks₁₂ A.val.toBlocks₂₁ A.val.toBlocks₂₂).1
  rw [Matrix.fromBlocks_toBlocks] at h
  obtain ⟨hd, hc⟩ := h.mp A.property.1
  change realUnitaryMatrix (complexActionMatrix A.val) = A.val
  ext (i | i) (j | j)
  · change (complexActionMatrix A.val i j).re = _
    simp [complexActionMatrix, Complex.mul_re]
  · change -(complexActionMatrix A.val i j).im = _
    have he := congrFun (congrFun hc i) j
    simpa [complexActionMatrix, Complex.mul_im, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂]
      using (congrArg Neg.neg he)
  · change (complexActionMatrix A.val i j).im = _
    simp [complexActionMatrix, Complex.mul_im]
  · change (complexActionMatrix A.val i j).re = _
    simpa [complexActionMatrix, Complex.mul_re, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
      using (congrFun (congrFun hd i) j).symm

private theorem symplectic_pathConnected {n : ℕ} (hn : 1 ≤ n) : PathConnectedSpace (SymplecticSpace n) := by
  obtain ⟨⟨E⟩, hsu⟩ := unitary_circle_special_unitary hn
  letI : SimplyConnectedSpace (SpecialUnitary n) := hsu
  let circleMap : Circle → UnitCircle := fun z => ⟨(z : ℂ), Circle.norm_coe z⟩
  have hCircle : Function.Surjective circleMap := fun z =>
    ⟨⟨z.val, mem_sphere_zero_iff_norm.mpr z.property⟩, Subtype.ext rfl⟩
  letI : PathConnectedSpace UnitCircle := hCircle.pathConnectedSpace (continuous_subtype_val.subtype_mk _)
  letI : PathConnectedSpace (ComplexUnitary n) := E.symm.surjective.pathConnectedSpace E.symm.continuous
  letI : PathConnectedSpace (UnitarySpace n) := realUnitary_surjective.pathConnectedSpace realUnitary_continuous
  have hc : Convex ℝ {S : GroupedRealMatrix n | IsSymmetricLie S} := by
    intro A hA B hB a b ha hb hab
    refine ⟨by rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hA.1, hB.1], ?_⟩
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, add_mul, mul_add,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
    rw [add_add_add_comm, ← smul_add, ← smul_add, hA.2, hB.2, smul_zero, smul_zero, zero_add]
  have hn0 : (0 : GroupedRealMatrix n) ∈ {S | IsSymmetricLie S} := by simp [IsSymmetricLie]
  letI : PathConnectedSpace (SymmetricLieSpace n) :=
    isPathConnected_iff_pathConnectedSpace.mp (hc.isPathConnected ⟨0, hn0⟩)
  obtain ⟨H, _⟩ := (symplectic_polar_topology hn).2
  exact H.symm.surjective.pathConnectedSpace H.symm.continuous

end SymplecticConnected

section ChartComparison

private structure CayleyWindow (n : ℕ) where
  cut : SymplecticCut n
  region : Set (GroupedRealMatrix n)
  convex : Convex ℝ region
  valid : ∀ Q ∈ region, (Q - canonicalJ n).det ≠ 0

private abbrev CayleyWindow.Coordinate {n : ℕ} (W : CayleyWindow n) :=
  {Q : GroupedRealMatrix n // Q ∈ W.region ∧ Q.transpose = Q}

private def CayleyWindow.matrix {n : ℕ} (W : CayleyWindow n) (x : W.Coordinate) : SymplecticSpace n :=
  ⟨uncayleyAt W.cut.val x.val, (uncayleyAt_symplectic W.cut.2.1 x.2.2 (W.valid _ x.2.1)).1⟩

private theorem CayleyWindow.continuous_matrix {n : ℕ} (W : CayleyWindow n) : Continuous W.matrix := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro x
  exact (analyticAt_uncayleyAt W.cut.val (W.valid _ x.2.1)).continuousAt.comp continuous_subtype_val.continuousAt

private def CayleyWindow.line {n : ℕ} (W : CayleyWindow n) (x y : W.Coordinate) : Path x y where
  toFun t := ⟨AffineMap.lineMap x.val y.val t.val, by
    rw [AffineMap.lineMap_apply_module]
    refine ⟨W.convex x.2.1 y.2.1 (by linarith [t.2.2]) t.2.1 (sub_add_cancel _ _), ?_⟩
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, x.2.2, y.2.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (AffineMap.lineMap_continuous).comp continuous_subtype_val
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private theorem CayleyWindow.path_homotopic_line {n : ℕ} (W : CayleyWindow n) {x y : W.Coordinate}
    (p : Path x y) : (p.map W.continuous_matrix).Homotopic ((W.line x y).map W.continuous_matrix) := by
  have h : p.Homotopic (W.line x y) := by
    let F (st : I × I) := W.line (p st.2) (W.line x y st.2) st.1
    refine ⟨{toFun := F, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_, prop' := ?_}⟩
    · apply Continuous.subtype_mk
      change Continuous (fun st : I × I => AffineMap.lineMap (p st.2).val ((W.line x y) st.2).val st.1.val)
      simp only [AffineMap.lineMap_apply_module]
      have hp : Continuous (fun st : I × I => (p st.2).val) := continuous_subtype_val.comp (p.continuous.comp continuous_snd)
      have hq : Continuous (fun st : I × I => ((W.line x y) st.2).val) :=
        continuous_subtype_val.comp ((W.line x y).continuous.comp continuous_snd)
      fun_prop
    · intro t; exact (W.line (p t) (W.line x y t)).source
    · intro t; exact (W.line (p t) (W.line x y t)).target
    · intro s t ht
      rcases ht with rfl | ht
      · apply Subtype.ext
        simp [F, line]
        rfl
      · rw [Set.mem_singleton_iff] at ht
        subst t
        apply Subtype.ext
        simp [F, line]
        rfl
  exact h.map ⟨W.matrix, W.continuous_matrix⟩

private def CayleyWindow.pathValue {n : ℕ} (W : CayleyWindow n) (f : RsFamily)
    (x y : W.Coordinate) : ℚ := f n (matrixPath ((W.line x y).map W.continuous_matrix))

private theorem CayleyWindow.pathValue_eq {n : ℕ} (W : CayleyWindow n) {f : RsFamily}
    (hf : RsCore f) (hn : 1 ≤ n) {x y : W.Coordinate} (p : Path x y) :
    f n (matrixPath (p.map W.continuous_matrix)) = W.pathValue f x y :=
  rsCore_matrixPath_homotopic hf hn (W.path_homotopic_line p)

private theorem CayleyWindow.pathValue_trans {n : ℕ} (W : CayleyWindow n) {f : RsFamily}
    (hf : RsCore f) (hn : 1 ≤ n) (x y z : W.Coordinate) :
    W.pathValue f x z = W.pathValue f x y + W.pathValue f y z := by
  rw [← W.pathValue_eq hf hn ((W.line x y).trans (W.line y z)), Path.map_trans,
    rsCore_matrixPath_trans hf hn]
  rfl

private theorem CayleyWindow.pathValue_nearby_endpoint {n : ℕ} (W : CayleyWindow n) {f : RsFamily}
    (hf : RsCore f) (hn : 1 ≤ n) (x y z : W.Coordinate)
    (h : ∀ t : I, ((W.matrix (W.line y z t)).val - 1).det ≠ 0) :
    W.pathValue f x y = W.pathValue f x z := by
  have hr := rsCore_nonfixed_zero hf hn ((W.line y z).map W.continuous_matrix) h
  rw [W.pathValue_trans hf hn x y z]
  change W.pathValue f y z = 0 at hr
  rw [hr, add_zero]

end ChartComparison

section UnipotentCayley

private theorem matrixQuadratic_radical_smul_finrank {d : Type*} [Fintype d] [DecidableEq d]
    {Q : Matrix d d ℝ} (hQ : Q.transpose = Q) {r : ℝ} (hr : r ≠ 0) :
    Module.finrank ℝ (r • Q).toQuadraticForm'.radical = Module.finrank ℝ Q.toQuadraticForm'.radical := by
  rw [matrixQuadratic_radical (by rw [Matrix.transpose_smul, hQ]), matrixQuadratic_radical hQ]
  have hker : (Matrix.toLin' (r • Q)).ker = (Matrix.toLin' Q).ker := by
    ext v
    simp [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.smul_mulVec, hr]
  rw [hker]

private theorem uncayleyAt_nullity {n : ℕ} (B : SymplecticCut n) {Q : GroupedRealMatrix n}
    (hQ : Q.transpose = Q) (hD : (Q - canonicalJ n).det ≠ 0) :
    Module.finrank ℝ (crossingSpace false (uncayleyAt B.val Q)) =
      Module.finrank ℝ (Q - cayleyAt B.val 1).toQuadraticForm'.radical := by
  have hp := uncayleyAt_symplectic B.2.1 hQ hD
  have hh := crossingChart_radical_finrank hp.1 B.2.1 hp.2 B.2.2
  rw [crossingChart, cayleyAt_uncayleyAt B.2.1 hQ hD,
    matrixQuadratic_radical_smul_finrank (by
      rw [Matrix.transpose_sub, hQ, cayleyAt_symmetric (by simp [IsSymplectic]) B.2.1 B.2.2])
      (show (-1 / 2 : ℝ) ≠ 0 by norm_num)] at hh
  exact hh.symm

private theorem uncayleyAt_nonfixed_of_det {n : ℕ} (B : SymplecticCut n) {Q : GroupedRealMatrix n}
    (hQ : Q.transpose = Q) (hD : (Q - canonicalJ n).det ≠ 0)
    (hNZ : (Q - cayleyAt B.val 1).det ≠ 0) : (uncayleyAt B.val Q - 1).det ≠ 0 := by
  have h := uncayleyAt_nullity B hQ hD
  rw [matrixQuadratic_radical (by
    rw [Matrix.transpose_sub, hQ, cayleyAt_symmetric (by simp [IsSymplectic]) B.2.1 B.2.2])] at h
  have hK : (Matrix.toLin' (Q - cayleyAt B.val 1)).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_det_ne_zero hNZ)
  rw [hK, finrank_bot, Submodule.finrank_eq_zero] at h
  exact mt crossingSpace_ne_bot_iff.mpr (not_not.mpr h)

private def minusOneCut (n : ℕ) : SymplecticCut n :=
  ⟨-1, by simp [IsSymplectic], by
    rw [sub_neg_eq_add, ← two_smul ℝ (1 : GroupedRealMatrix n), Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)⟩

@[simp] private theorem cayleyAt_minus_one_one (n : ℕ) :
    cayleyAt (-1 : GroupedRealMatrix n) 1 = 0 := by simp [cayleyAt]

private theorem cayley_unipotent_has_scalings {n : ℕ} {A : GroupedRealMatrix n}
    (hA : IsSymplectic A) (hN : IsNilpotent (A - 1)) :
    (A - (minusOneCut n).val).det ≠ 0 ∧
      let S := cayleyAt (minusOneCut n).val A
      S.transpose = S ∧ ∀ r : ℝ, (r • S - canonicalJ n).det ≠ 0 := by
  let N := A - 1
  let D := A + 1
  let J := canonicalJ n
  have hD : D = (2 : ℝ) • (1 + (1 / 2 : ℝ) • N) := by
    dsimp only [D, N]
    module
  have hU : IsUnit D := by
    have he : IsNilpotent ((1 / 2 : ℝ) • N) := hN.smul _
    rw [hD, Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map (algebraMap ℝ _)).mul he.isUnit_one_add
  have hDdet := (Matrix.isUnit_iff_isUnit_det D).mp hU
  have hNZ : (A - (minusOneCut n).val).det ≠ 0 := by
    change (A - (-1)).det ≠ 0
    rw [sub_neg_eq_add]
    exact hDdet.ne_zero
  refine ⟨hNZ, cayleyAt_symmetric hA (minusOneCut n).2.1 hNZ, ?_⟩
  intro r
  letI : Invertible D := Matrix.invertibleOfIsUnitDet D hDdet
  have hComm : Commute N D := by
    rw [hD]
    exact ((Commute.one_right N).add_right ((Commute.refl N).smul_right _)).smul_right _
  have hComm' : Commute N D⁻¹ := by
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact hComm.invOf_right
  have hnp : IsNilpotent (r • (N * D⁻¹)) := (hComm'.isNilpotent_mul_right hN).smul _
  have huJ : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).mpr (Matrix.isUnit_det_J (Fin n) ℝ)
  have hS : cayleyAt (minusOneCut n).val A = J * (N * D⁻¹) := by
    simp [cayleyAt, D, N, J, minusOneCut, sub_eq_add_neg]
  have he : r • cayleyAt (minusOneCut n).val A - J = -(J * (1 - r • (N * D⁻¹))) := by
    rw [hS, mul_sub, mul_one, mul_smul_comm, neg_sub]
  change (r • cayleyAt (minusOneCut n).val A - J).det ≠ 0
  rw [he]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (huJ.mul hnp.isUnit_one_sub).neg).ne_zero

end UnipotentCayley

section LaunchComparison

private theorem cayleyWindow_coordinates_path {n : ℕ} (W : CayleyWindow n)
    {A B : SymplecticSpace n} (p : Path A B)
    (h : ∀ t : I, ((p t).val - W.cut.val).det ≠ 0 ∧ cayleyAt W.cut.val (p t).val ∈ W.region) :
    ∃ x y : W.Coordinate, ∃ q : Path x y,
      x.val = cayleyAt W.cut.val A.val ∧ y.val = cayleyAt W.cut.val B.val ∧
      ∀ t : I, W.matrix (q t) = p t := by
  let C (t : I) : W.Coordinate := ⟨cayleyAt W.cut.val (p t).val, (h t).2,
    cayleyAt_symmetric (p t).property W.cut.2.1 (h t).1⟩
  have hc : Continuous C := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro t
    have hv : ContinuousAt (fun s : I => (p s).val) t :=
      (continuous_subtype_val.comp p.continuous).continuousAt
    exact ContinuousAt.comp' (f := fun u : I => (p u).val) (g := cayleyAt W.cut.val)
      (continuousAt_cayleyAt (h t).1) hv
  refine ⟨C 0, C 1, ⟨⟨C, hc⟩, rfl, rfl⟩, by simp [C], by simp [C], ?_⟩
  intro t
  exact Subtype.ext (uncayleyAt_cayleyAt W.cut.2.1 (h t).1)

private theorem CayleyWindow.pathValue_of_path {n : ℕ} (W : CayleyWindow n) {f : RsFamily}
    (hf : RsCore f) (hn : 1 ≤ n) {A B : SymplecticSpace n} (p : Path A B)
    (h : ∀ t : I, ((p t).val - W.cut.val).det ≠ 0 ∧ cayleyAt W.cut.val (p t).val ∈ W.region)
    (x y : W.Coordinate) (hx : x.val = cayleyAt W.cut.val A.val) (hy : y.val = cayleyAt W.cut.val B.val) :
    f n (matrixPath p) = W.pathValue f x y := by
  obtain ⟨X, Y, q, hX, hY, hq⟩ := cayleyWindow_coordinates_path W p h
  have hr := W.pathValue_eq hf hn q
  have hp : Set.EqOn (matrixPath p) (matrixPath (q.map W.continuous_matrix)) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    rw [matrixPath, matrixPath, Path.extend_apply _ ht, Path.extend_apply _ ht]
    exact congrArg Subtype.val (hq ⟨t, ht⟩).symm
  exact (rsCore_congr hf hn (matrixPath_isPath _) (matrixPath_isPath _) hp).trans
    (hr.trans (congrArg₂ (W.pathValue f) (Subtype.ext (hX.trans hx.symm)) (Subtype.ext (hY.trans hy.symm))))

private theorem strictlyPositiveMatrix_smul {d : Type*} [Fintype d] {A : Matrix d d ℝ}
    (hA : StrictlyPositiveMatrix A) {r : ℝ} (hr : 0 < r) : StrictlyPositiveMatrix (r • A) := by
  intro v hv
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hr (hA v hv)

private theorem strictlyPositiveMatrix_line {d : Type*} [Fintype d] {A B : Matrix d d ℝ}
    (hA : StrictlyPositiveMatrix A) (hB : StrictlyPositiveMatrix B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictlyPositiveMatrix (AffineMap.lineMap A B t) := by
  intro v hv
  rw [AffineMap.lineMap_apply_module, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  by_cases he : t = 0
  · simpa [he] using hA v hv
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hA v hv).le)
      (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm he)) (hB v hv))

private theorem eventually_signed_positive_change {d : Type*} [Fintype d] [DecidableEq d]
    {F : ℝ → Matrix d d ℝ} {V : Matrix d d ℝ} {t : ℝ} (hF : HasDerivAt F V t) {s : ℝ}
    (hV : StrictlyPositiveMatrix (s • V)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), StrictlyPositiveMatrix (s • (F (t + r) - F t)) := by
  have hc : Continuous (fun X : Matrix d d ℝ => s • X) := by fun_prop
  have h : Tendsto (fun r => s • (r⁻¹ • (F (t + r) - F t))) (𝓝[>] (0 : ℝ)) (𝓝 (s • V)) :=
    hc.continuousAt.tendsto.comp hF.tendsto_slope_zero_right
  have hn := h (isOpen_strictlyPositiveMatrix.mem_nhds hV)
  filter_upwards [hn, self_mem_nhdsWithin] with r hr hr'
  have hpr : 0 < r := hr'
  have hp := strictlyPositiveMatrix_smul hr hpr
  simpa only [Function.comp_apply, id_eq, smul_smul, mul_left_comm r s, mul_inv_cancel₀ hpr.ne', mul_one] using hp

private theorem rotatingPath_signed_change {n : ℕ} {A : GroupedRealMatrix n} (hA : IsSymplectic A)
    (B : SymplecticCut n) (hAB : (A - B.val).det ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), StrictlyPositiveMatrix
      (s • (cayleyAt B.val (rotatingPath A (-s) r) - cayleyAt B.val A)) := by
  obtain ⟨V, hV, hpos⟩ := rotation_chart_positive_at_source hA B hAB
  have hr : HasDerivAt (fun t : ℝ => s * t) s 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
  have h := hV.scomp_of_eq 0 hr (show (0 : ℝ) = s * 0 by simp)
  have hp : HasDerivAt (cayleyAt B.val ∘ rotatingPath A (-s)) (s • V) 0 := by
    have he : (cayleyAt B.val ∘ rotatingPath A (-1)) ∘ (fun t : ℝ => s * t) =
        cayleyAt B.val ∘ rotatingPath A (-s) := by
      funext t
      simp only [Function.comp_apply]
      rw [rotatingPath_rescale A (-1) (s * t), rotatingPath_rescale A (-s) t]
      congr 1
      ring
    rwa [he] at h
  have hpos' : StrictlyPositiveMatrix (s • (s • V)) := by
    rw [smul_smul]
    exact strictlyPositiveMatrix_smul hpos (mul_self_pos.mpr hs)
  simpa only [zero_add, Function.comp_apply, rotatingPath_zero] using eventually_signed_positive_change hp hpos'

private theorem CayleyWindow.directed_endpoints_agree {n : ℕ} (W : CayleyWindow n)
    {f : RsFamily} (hf : RsCore f) (hn : 1 ≤ n) (x y z : W.Coordinate)
    {s : ℝ} (hs : s ≠ 0) {U : Set (GroupedRealMatrix n)} (hU : Convex ℝ U)
    (hdet : ∀ R ∈ U, R.transpose = R → StrictlyPositiveMatrix
      (R - s • (x.val - cayleyAt W.cut.val 1)) → R.det ≠ 0)
    (hy : s • (y.val - cayleyAt W.cut.val 1) ∈ U) (hz : s • (z.val - cayleyAt W.cut.val 1) ∈ U)
    (hypos : StrictlyPositiveMatrix (s • (y.val - x.val))) (hzpos : StrictlyPositiveMatrix (s • (z.val - x.val))) :
    W.pathValue f x y = W.pathValue f x z := by
  apply W.pathValue_nearby_endpoint hf hn
  intro t
  let w := W.line y z t
  have hsym : (cayleyAt W.cut.val 1).transpose = cayleyAt W.cut.val 1 :=
    cayleyAt_symmetric (by simp [IsSymplectic]) W.cut.2.1 W.cut.2.2
  have hwu : s • (w.val - cayleyAt W.cut.val 1) ∈ U := by
    have he : s • (w.val - cayleyAt W.cut.val 1) =
        AffineMap.lineMap (s • (y.val - cayleyAt W.cut.val 1)) (s • (z.val - cayleyAt W.cut.val 1)) t.val := by
      change s • (AffineMap.lineMap y.val z.val t.val - cayleyAt W.cut.val 1) = _
      simp only [AffineMap.lineMap_apply_module]
      module
    rw [he, AffineMap.lineMap_apply_module]
    exact hU hy hz (by linarith [t.2.2]) t.2.1 (sub_add_cancel _ _)
  have hwpos : StrictlyPositiveMatrix
      (s • (w.val - cayleyAt W.cut.val 1) - s • (x.val - cayleyAt W.cut.val 1)) := by
    have he : s • (w.val - cayleyAt W.cut.val 1) - s • (x.val - cayleyAt W.cut.val 1) =
        AffineMap.lineMap (s • (y.val - x.val)) (s • (z.val - x.val)) t.val := by
      change s • (AffineMap.lineMap y.val z.val t.val - cayleyAt W.cut.val 1) - _ = _
      simp only [AffineMap.lineMap_apply_module]
      module
    rw [he]
    exact strictlyPositiveMatrix_line hypos hzpos t.2
  have hnz := hdet _ hwu (by rw [Matrix.transpose_smul, Matrix.transpose_sub, w.2.2, hsym]) hwpos
  rw [Matrix.det_smul] at hnz
  exact uncayleyAt_nonfixed_of_det W.cut w.2.2 (W.valid _ w.2.1) (mt (mul_eq_zero_of_right _) hnz)

end LaunchComparison

section LaunchValues

private def LaunchAgreement {n : ℕ} (f g : RsFamily) (A : GroupedRealMatrix n) (s : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), f n (rotatingPath A (-s * r)) = g n (rotatingPath A (-s * r))

private theorem rotatingPath_continuous {n : ℕ} (A : GroupedRealMatrix n) (s : ℝ) :
    Continuous fun r => rotatingPath A s r :=
  continuous_const.mul (continuous_iff_continuousAt.mpr fun t =>
    (exponentialPath_analyticAt (s • (1 : GroupedRealMatrix n)) t).continuousAt)

private theorem rotatingPath_isPath {n : ℕ} {A : GroupedRealMatrix n} (hA : IsSymplectic A) (s : ℝ) :
    IsPath (rotatingPath A s) 1 := by
  refine ⟨(rotatingPath_continuous A s).continuousOn, fun t _ => ?_⟩
  exact mem_symplecticGroup.mp (mul_mem (mem_symplecticGroup.mpr hA)
    (mem_symplecticGroup.mpr (exponentialPath_symplectic (by simp) t)))

private theorem CayleyWindow.launch_compare {n : ℕ} (W : CayleyWindow n)
    (hW : IsOpen W.region) {f g : RsFamily} (hf : RsCore f) (hg : RsCore g) (hn : 1 ≤ n)
    (x y : W.Coordinate) {s : ℝ} (hs : s ≠ 0) {U : Set (GroupedRealMatrix n)} (hU : IsOpen U)
    (hUcv : Convex ℝ U)
    (hUdet : ∀ R ∈ U, R.transpose = R → StrictlyPositiveMatrix
      (R - s • (x.val - cayleyAt W.cut.val 1)) → R.det ≠ 0)
    (hx : s • (x.val - cayleyAt W.cut.val 1) ∈ U) (hy : s • (y.val - cayleyAt W.cut.val 1) ∈ U)
    (hypos : StrictlyPositiveMatrix (s • (y.val - x.val))) :
    LaunchAgreement f g (W.matrix x).val s ↔ W.pathValue f x y = W.pathValue g x y := by
  let A := W.matrix x
  have hA : (A.val - W.cut.val).det ≠ 0 := (uncayleyAt_symplectic W.cut.2.1 x.2.2 (W.valid _ x.2.1)).2
  have hAx : cayleyAt W.cut.val A.val = x.val := cayleyAt_uncayleyAt W.cut.2.1 x.2.2 (W.valid _ x.2.1)
  let F : ℝ → GroupedRealMatrix n := rotatingPath A.val (-s)
  let Z := cayleyAt W.cut.val ∘ F
  have hF : Continuous F := rotatingPath_continuous A.val (-s)
  have hF0 : F 0 = A.val := rotatingPath_zero _ _
  have hcut : ∀ᶠ t in 𝓝 (0 : ℝ), (F t - W.cut.val).det ≠ 0 :=
    ((hF.sub (continuous_const (y := W.cut.val))).matrix_det).continuousAt.eventually_ne
      (show (F 0 - W.cut.val).det ≠ 0 by rwa [hF0])
  have hZ : ContinuousAt Z 0 :=
    (continuousAt_cayleyAt (by rw [hF0]; exact hA)).comp hF.continuousAt
  have hZ0 : Z 0 = x.val := (congrArg (cayleyAt W.cut.val) hF0).trans hAx
  have hWin : ∀ᶠ t in 𝓝 (0 : ℝ), Z t ∈ W.region := hZ (hW.mem_nhds (hZ0.symm ▸ x.2.1))
  have hUin : ∀ᶠ t in 𝓝 (0 : ℝ), s • (Z t - cayleyAt W.cut.val 1) ∈ U := by
    have hcont : ContinuousAt (fun t : ℝ => s • (Z t - cayleyAt W.cut.val 1)) 0 := by fun_prop
    exact hcont (hU.mem_nhds (show s • (Z 0 - cayleyAt W.cut.val 1) ∈ U by rwa [hZ0]))
  obtain ⟨δ, hδ, hN⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds ((hcut.and (hWin.and hUin)) : ∀ᶠ t in 𝓝 (0 : ℝ), _))
  have hrad : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ δ := Ioc_mem_nhdsGT hδ
  have hcmp : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      f n (rotatingPath A.val (-s * r)) = W.pathValue f x y ∧
      g n (rotatingPath A.val (-s * r)) = W.pathValue g x y := by
    filter_upwards [hrad, rotatingPath_signed_change A.property W.cut hA hs] with r hr hpos
    let p := rotatingPath A.val (-s * r)
    have hpp : IsPath p 1 := rotatingPath_isPath A.property _
    have hp (t : ℝ) : p t = F (r * t) := by
      change rotatingPath A.val (-s * r) t = rotatingPath A.val (-s) (r * t)
      rw [rotatingPath_rescale A.val (-s * r) t, rotatingPath_rescale A.val (-s) (r * t), mul_assoc]
    have hWf (t : I) : (p t - W.cut.val).det ≠ 0 ∧ cayleyAt W.cut.val (p t) ∈ W.region := by
      rw [hp]
      have h := hN (show r * t.val ∈ Icc 0 δ from
        ⟨mul_nonneg hr.1.le t.2.1, (mul_le_of_le_one_right hr.1.le t.2.2).trans hr.2⟩)
      exact ⟨h.1, h.2.1⟩
    have h1 : p 1 = F r := by rw [hp, mul_one]
    let z : W.Coordinate := ⟨Z r, (hN (show r ∈ Icc 0 δ from ⟨hr.1.le, hr.2⟩)).2.1, cayleyAt_symmetric
      (by rw [← h1]; exact hpp.2 _ unitInterval.one_mem)
      W.cut.2.1 (hN (show r ∈ Icc 0 δ from ⟨hr.1.le, hr.2⟩)).1⟩
    have hx' : x.val = cayleyAt W.cut.val (p 0) := by simpa only [p, rotatingPath_zero] using hAx.symm
    have hz' : z.val = cayleyAt W.cut.val (p 1) := by rw [hp, mul_one]; rfl
    have hv {j : RsFamily} (hj : RsCore j) : j n p = W.pathValue j x y := by
      have he := W.pathValue_of_path hj hn (asPath p hpp) hWf x z hx' hz'
      have hr' := rsCore_congr hj hn (matrixPath_isPath (asPath p hpp)) hpp (matrixPath_asPath hpp)
      exact hr'.symm.trans (he.trans (W.directed_endpoints_agree hj hn x z y hs hUcv hUdet
        (hN (show r ∈ Icc 0 δ from ⟨hr.1.le, hr.2⟩)).2.2 hy (by simpa only [z, Z, Function.comp_apply, ← hAx] using hpos) hypos))
    exact ⟨hv hf, hv hg⟩
  change (∀ᶠ r in 𝓝[>] (0 : ℝ), f n (rotatingPath A.val (-s * r)) = g n (rotatingPath A.val (-s * r))) ↔ _
  constructor
  · intro h
    obtain ⟨_, ⟨h₁, h₂⟩, h₃⟩ := (hcmp.and h).exists
    exact h₁.symm.trans (h₃.trans h₂)
  · intro h
    exact hcmp.mono fun _ h' => h'.1.trans (h.trans h'.2.symm)

private theorem CayleyWindow.pathValue_zero_of_constant_nullity {n : ℕ} (W : CayleyWindow n)
    {f : RsFamily} (hf : RsCore f) (hn : 1 ≤ n) {x y : W.Coordinate} (p : Path x y) {k : ℕ}
    (h : ∀ t : I, Module.finrank ℝ (crossingSpace false (W.matrix (p t)).val) = k) :
    W.pathValue f x y = 0 := by
  rw [← W.pathValue_eq hf hn p]
  apply hf.2.2.2 n hn _ (matrixPath_isPath _) k
  intro t ht
  rw [matrixPath, Path.extend_apply _ ht]
  exact h ⟨t, ht⟩

private theorem CayleyWindow.launch_transfer {n : ℕ} (W : CayleyWindow n) (hW : IsOpen W.region)
    {f g : RsFamily} (hf : RsCore f) (hg : RsCore g) (hn : 1 ≤ n)
    {x y : W.Coordinate} (p : Path x y) {k : ℕ}
    (hnull : ∀ t : I, Module.finrank ℝ (crossingSpace false (W.matrix (p t)).val) = k)
    {s : ℝ} (hs : s ≠ 0) {δ : ℝ} (hδ : 0 < δ) {U : Set (GroupedRealMatrix n)}
    (hU : IsOpen U) (hUv : Convex ℝ U)
    (hRoom : ∀ t : I, (p t).val + (δ * s) • 1 ∈ W.region ∧
      s • ((p t).val - cayleyAt W.cut.val 1) ∈ U ∧
      s • (((p t).val + (δ * s) • 1) - cayleyAt W.cut.val 1) ∈ U)
    (hdet : ∀ t : I, ∀ R ∈ U, R.transpose = R →
      StrictlyPositiveMatrix (R - s • ((p t).val - cayleyAt W.cut.val 1)) → R.det ≠ 0) :
    LaunchAgreement f g (W.matrix x).val s ↔ LaunchAgreement f g (W.matrix y).val s := by
  let shift (t : I) : W.Coordinate := ⟨(p t).val + (δ * s) • 1, (hRoom t).1, by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, (p t).2.2]⟩
  let q : Path (shift 0) (shift 1) := ⟨⟨shift,
    ((continuous_subtype_val.comp p.continuous).add continuous_const).subtype_mk _⟩, rfl, rfl⟩
  have hpos (t : I) : StrictlyPositiveMatrix (s • ((shift t).val - (p t).val)) := by
    have he : s • ((shift t).val - (p t).val) = (δ * (s * s)) • (1 : GroupedRealMatrix n) := by
      change s • ((p t).val + (δ * s) • 1 - (p t).val) = _
      rw [add_sub_cancel_left, smul_smul]
      ring_nf
    rw [he]
    exact strictlyPositiveMatrix_smul_one (mul_pos hδ (mul_self_pos.mpr hs))
  have hrank (t : I) : ((W.matrix (shift t)).val - 1).det ≠ 0 := by
    have hbase := cayleyAt_symmetric (by simp [IsSymplectic]) W.cut.2.1 W.cut.2.2
    have hpos' : StrictlyPositiveMatrix
        (s • ((shift t).val - cayleyAt W.cut.val 1) - s • ((p t).val - cayleyAt W.cut.val 1)) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
      exact hpos t
    have hgood := hdet t _ (hRoom t).2.2
      (by rw [Matrix.transpose_smul, Matrix.transpose_sub, (shift t).2.2, hbase]) hpos'
    rw [Matrix.det_smul] at hgood
    exact uncayleyAt_nonfixed_of_det W.cut (shift t).2.2 (W.valid _ (shift t).2.1)
      (mt (mul_eq_zero_of_right _) hgood)
  have hcompare {j : RsFamily} (hj : RsCore j) :
      W.pathValue j x (shift 0) = W.pathValue j y (shift 1) := by
    have hzero := W.pathValue_zero_of_constant_nullity hj hn p hnull
    have hzero' := rsCore_nonfixed_zero hj hn (q.map W.continuous_matrix) hrank
    rw [W.pathValue_eq hj hn q] at hzero'
    have h₁ := W.pathValue_trans hj hn x y (shift 1)
    have h₂ := W.pathValue_trans hj hn x (shift 0) (shift 1)
    rw [hzero, zero_add] at h₁
    rw [hzero', add_zero] at h₂
    exact h₂.symm.trans h₁
  have hleft := W.launch_compare hW hf hg hn (p 0) (shift 0) hs hU hUv (hdet 0)
    (hRoom 0).2.1 (hRoom 0).2.2 (hpos 0)
  have hright := W.launch_compare hW hf hg hn (p 1) (shift 1) hs hU hUv (hdet 1)
    (hRoom 1).2.1 (hRoom 1).2.2 (hpos 1)
  rw [p.source] at hleft
  rw [p.target] at hright
  rw [hleft, hright, hcompare hf, hcompare hg]

set_option maxHeartbeats 1200000 in
private theorem launch_agreement_of_constant_nullity {n : ℕ} {f g : RsFamily}
    (hf : RsCore f) (hg : RsCore g) (hn : 1 ≤ n) {A B : SymplecticSpace n} (p : Path A B)
    {k : ℕ} (hnull : ∀ t : I, Module.finrank ℝ (crossingSpace false (p t).val) = k)
    {s : ℝ} (hs : s ≠ 0) : LaunchAgreement f g A.val s ↔ LaunchAgreement f g B.val s := by
  let G (t : I) := LaunchAgreement f g (p t).val s
  have hG : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨b, hb, hab, hib⟩ := exists_common_cut (p t).property
    let B₀ : SymplecticCut n := ⟨b, hb, hib⟩
    let Z (u : I) := cayleyAt b (p u).val
    let R := cayleyAt b 1
    let K := s • (Z t - R)
    have hZ : ContinuousAt Z t := by
      have hp : ContinuousAt (fun u : I => (p u).val) t :=
        (continuous_subtype_val.comp p.continuous).continuousAt
      exact ContinuousAt.comp' (f := fun u : I => (p u).val) (g := cayleyAt b)
        (continuousAt_cayleyAt hab) hp
    have hv := exists_cayleyAt_invertible hb hab
    have hV : IsOpen {X : GroupedRealMatrix n | (X - canonicalJ n).det ≠ 0} :=
      isOpen_ne.preimage ((continuous_id.sub continuous_const).matrix_det)
    obtain ⟨a, ha, hA⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hv)
    let W : CayleyWindow n := ⟨B₀, Metric.ball (Z t) a, convex_ball _ _, fun X hX => hA hX⟩
    have hWo : IsOpen W.region := Metric.isOpen_ball
    obtain ⟨U₀, hU₀, hK, hR⟩ := exists_positive_increment_neighborhood (K := K)
    obtain ⟨d, hd, hUD⟩ := Metric.mem_nhds_iff.mp (hU₀.mem_nhds hK)
    let U := Metric.ball K d
    have hu : IsOpen U := Metric.isOpen_ball
    have huK : K ∈ U := Metric.mem_ball_self hd
    let C (X : GroupedRealMatrix n) (r : ℝ) := X + (r * s) • (1 : GroupedRealMatrix n)
    have hC : Continuous (fun z : GroupedRealMatrix n × ℝ => C z.1 z.2) := by
      unfold C
      fun_prop
    have hF : Continuous (fun z : GroupedRealMatrix n × ℝ => s • (C z.1 z.2 - R)) := by
      fun_prop
    have hE : ∀ᶠ z : GroupedRealMatrix n × ℝ in 𝓝 (Z t, 0), C z.1 z.2 ∈ W.region ∧
        s • (C z.1 z.2 - R) ∈ U := by
      apply Filter.Eventually.and
      · exact hC.continuousAt (hWo.mem_nhds (by simpa [C, W] using Metric.mem_ball_self (x := Z t) ha))
      · exact hF.continuousAt (hu.mem_nhds (by simpa [C, K] using huK))
    obtain ⟨V, L, hVo, hVt, hLo, hL0, hVL⟩ := mem_nhds_prod_iff'.mp hE
    have hright : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨δ, hδ, hδL⟩ := (hright.and (nhdsWithin_le_nhds (hLo.mem_nhds hL0) :
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ L)).exists
    have hpos : 0 < δ := hδ
    have hcut : ∀ᶠ u in 𝓝 t, ((p u).val - b).det ≠ 0 :=
      (((continuous_subtype_val.comp p.continuous).sub continuous_const).matrix_det).continuousAt.eventually_ne hab
    have hnear := hcut.and (hZ (hVo.mem_nhds hVt))
    obtain ⟨η, hη, hN⟩ := Metric.mem_nhds_iff.mp hnear
    filter_upwards [Metric.ball_mem_nhds t hη] with u huη
    have htη : t ∈ Metric.ball t η := Metric.mem_ball_self hη
    let Q := p.subpath t u
    have hsub (v : I) : Set.Icc.convexComb t u v ∈ Metric.ball t η := by
      change dist ((Set.Icc.convexComb t u v : I) : ℝ) t.val < η
      rw [show (Set.Icc.convexComb t u v : I).val = AffineMap.lineMap t.val u.val v.val by simp [AffineMap.lineMap_apply_module, Set.Icc.coe_convexComb],
        dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg v.2.1]
      exact (mul_le_of_le_one_left dist_nonneg v.2.2).trans_lt (by rwa [dist_comm])
    have hpath (v : I) : ((Q v).val - W.cut.val).det ≠ 0 ∧ cayleyAt W.cut.val (Q v).val ∈ W.region := by
      have hh := hN (hsub v)
      have hh' := (hVL (show (Z (Set.Icc.convexComb t u v), (0 : ℝ)) ∈ V ×ˢ L from ⟨hh.2, hL0⟩)).1
      refine ⟨hh.1, ?_⟩
      change Z (Set.Icc.convexComb t u v) ∈ W.region
      simpa only [C, zero_mul, zero_smul, add_zero] using hh' 
    obtain ⟨x, y, q, hx, hy, hxq⟩ := cayleyWindow_coordinates_path W Q hpath
    have hM (v : I) : (q v).val = Z (Set.Icc.convexComb t u v) := by
      change (q v).val = cayleyAt b (Q v).val
      rw [← hxq v]
      exact (cayleyAt_uncayleyAt hb (q v).2.2 (W.valid _ (q v).2.1)).symm
    have hRoom (v : I) : (q v).val + (δ * s) • 1 ∈ W.region ∧
        s • ((q v).val - cayleyAt W.cut.val 1) ∈ U ∧
        s • (((q v).val + (δ * s) • 1) - cayleyAt W.cut.val 1) ∈ U := by
      have hqV : (q v).val ∈ V := (hM v).symm ▸ (hN (hsub v)).2
      have h0 := hVL (show ((q v).val, 0) ∈ V ×ˢ L from ⟨hqV, hL0⟩)
      have hδ := hVL (show ((q v).val, δ) ∈ V ×ˢ L from ⟨hqV, hδL⟩)
      refine ⟨hδ.1, ?_, hδ.2⟩
      simpa [C, W, B₀, R] using h0.2
    have hq (v : I) : Module.finrank ℝ (crossingSpace false (W.matrix (q v)).val) = k :=
      (congrArg (fun (A : SymplecticSpace n) => Module.finrank ℝ (crossingSpace false A.val)) (hxq v)).trans
        (hnull (Set.Icc.convexComb t u v))
    have hRs : R.transpose = R := cayleyAt_symmetric (by simp [IsSymplectic]) hb hib
    have hrad (v : I) : Module.finrank ℝ (s • ((q v).val - R)).toQuadraticForm'.radical = k := by
      rw [matrixQuadratic_radical_smul_finrank (by rw [Matrix.transpose_sub, (q v).2.2, hRs]) hs]
      exact (uncayleyAt_nullity W.cut (q v).2.2 (W.valid _ (q v).2.1)).symm.trans (hq v)
    have hKrad : Module.finrank ℝ K.toQuadraticForm'.radical = k := by
      rw [show K = s • (Z t - R) from rfl,
        matrixQuadratic_radical_smul_finrank (by
          rw [Matrix.transpose_sub, cayleyAt_symmetric (p t).property hb hab, hRs]) hs]
      have hz := uncayleyAt_nullity B₀ (cayleyAt_symmetric (p t).property hb hab) hv
      have he : uncayleyAt b (Z t) = (p t).val := uncayleyAt_cayleyAt hb hab
      change Module.finrank ℝ (crossingSpace false (uncayleyAt b (Z t))) = _ at hz
      rw [he] at hz
      exact hz.symm.trans (hnull t)
    have hdets (v : I) : ∀ X ∈ U, X.transpose = X →
        StrictlyPositiveMatrix (X - s • ((q v).val - cayleyAt W.cut.val 1)) → X.det ≠ 0 := by
      intro X hX hsX hpX
      exact hR _ (hUD (hRoom v).2.1) _ (hUD hX) hsX ((hrad v).trans hKrad.symm) hpX
    have hTransfer := W.launch_transfer hWo hf hg hn q hq hs hpos hu (convex_ball _ _) hRoom hdets
    have h0 : W.matrix x = p t := by simpa [Q] using hxq 0
    have h1 : W.matrix y = p u := by simpa [Q] using hxq 1
    rw [h0, h1] at hTransfer
    exact propext hTransfer.symm
  have he := hG.apply_eq_of_preconnectedSpace 0 1
  simpa [G] using Iff.of_eq he

private theorem exists_launch_window {n : ℕ} {f g : RsFamily} (hf : RsCore f) (hg : RsCore g)
    (hn : 1 ≤ n) {A : SymplecticSpace n} (B : SymplecticCut n) (hAB : (A.val - B.val).det ≠ 0)
    {s : ℝ} (hs : s ≠ 0) :
    ∃ W : CayleyWindow n, W.cut = B ∧ IsOpen W.region ∧ ∃ x : W.Coordinate,
      x.val = cayleyAt B.val A.val ∧ W.matrix x = A ∧
      ∀ y : W.Coordinate, StrictlyPositiveMatrix (s • (y.val - x.val)) →
        (LaunchAgreement f g A.val s ↔ W.pathValue f x y = W.pathValue g x y) := by
  let C := cayleyAt B.val A.val
  let R := cayleyAt B.val (1 : GroupedRealMatrix n)
  let K := s • (C - R)
  obtain ⟨U₀, hU₀, hK, hR⟩ := exists_positive_increment_neighborhood (K := K)
  obtain ⟨a, ha, hA⟩ := Metric.mem_nhds_iff.mp (hU₀.mem_nhds hK)
  let U := Metric.ball K a
  have hQ : IsOpen {Q : GroupedRealMatrix n | (Q - canonicalJ n).det ≠ 0} :=
    isOpen_ne.preimage ((continuous_id.sub continuous_const).matrix_det)
  have hF : Continuous (fun X : GroupedRealMatrix n => s • (X - R)) := by fun_prop
  have hC : {Q : GroupedRealMatrix n | (Q - canonicalJ n).det ≠ 0} ∩
      (fun X : GroupedRealMatrix n => s • (X - R)) ⁻¹' U ∈ 𝓝 C :=
    inter_mem (hQ.mem_nhds (exists_cayleyAt_invertible B.2.1 hAB))
      ((Metric.isOpen_ball.preimage hF).mem_nhds (show K ∈ U from Metric.mem_ball_self ha))
  obtain ⟨b, hb, hB⟩ := Metric.mem_nhds_iff.mp hC
  let W : CayleyWindow n := ⟨B, Metric.ball C b, convex_ball _ _, fun Q hQ => (hB hQ).1⟩
  let x : W.Coordinate := ⟨C, Metric.mem_ball_self hb, cayleyAt_symmetric A.property B.2.1 hAB⟩
  have hAx : W.matrix x = A := Subtype.ext (uncayleyAt_cayleyAt B.2.1 hAB)
  refine ⟨W, rfl, Metric.isOpen_ball, x, rfl, hAx, fun y hy => ?_⟩
  have hd (X : GroupedRealMatrix n) (hX : X ∈ U) (hsX : X.transpose = X)
      (hpos : StrictlyPositiveMatrix (X - K)) : X.det ≠ 0 := hR _ hK _ (hA hX) hsX rfl hpos
  have h := W.launch_compare Metric.isOpen_ball hf hg hn x y hs Metric.isOpen_ball (convex_ball _ _) hd
    (hB x.2.1).2 (hB y.2.1).2 hy
  rwa [hAx] at h

private theorem cayleyAt_hasDerivAt_from_jet {n : ℕ} {p : ℝ → GroupedRealMatrix n} {V : GroupedRealMatrix n}
    {t : ℝ} (hp : HasDerivAt p V t) (B : SymplecticCut n) (hAB : (p t - B.val).det ≠ 0) :
    HasDerivAt (cayleyAt B.val ∘ p) ((-2 : ℝ) • chartJet B.val (p t, V)) t := by
  have hb := hasDerivWithinAt_univ.mp (hasDerivWithinAt_crossingChart (s := univ) hp.hasDerivWithinAt hAB)
  have he : cayleyAt B.val ∘ p =
      fun t => (-2 : ℝ) • crossingChart B.val (p t) + cayleyAt B.val 1 := by
    funext x
    simp only [Function.comp_apply, crossingChart, smul_smul]
    norm_num
  rw [he]
  exact (hb.const_smul (-2 : ℝ)).add_const (cayleyAt B.val 1)

private theorem rsCore_values_eq_of_nearby_nonfixed {n : ℕ} {f g : RsFamily}
    (hf : RsCore f) (hg : RsCore g) (hn : 1 ≤ n) {A B : SymplecticSpace n} (p : Path A B)
    (h : ∀ t, ((p t).val - 1).det ≠ 0) : f n (matrixPath p) = g n (matrixPath p) :=
  (rsCore_nonfixed_zero hf hn p h).trans (rsCore_nonfixed_zero hg hn p h).symm

private theorem subpath_in_parameter_ball {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) {t u : I} {ε : ℝ} (hu : u ∈ Metric.ball t ε) (v : I) :
    ∃ w ∈ Metric.ball t ε, p.subpath t u v = p w := by
  refine ⟨Set.Icc.convexComb t u v, ?_, rfl⟩
  change dist ((Set.Icc.convexComb t u v : I) : ℝ) t.val < ε
  rw [show (Set.Icc.convexComb t u v : I).val = AffineMap.lineMap t.val u.val v.val by simp [AffineMap.lineMap_apply_module, Set.Icc.coe_convexComb],
    dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg v.2.1]
  exact (mul_le_of_le_one_left dist_nonneg v.2.2).trans_lt (by rwa [dist_comm])

private theorem agreement_on_definite_jet_path {n : ℕ} {f g : RsFamily}
    (hf : RsCore f) (hg : RsCore g) (hn : 1 ≤ n)
    (hLaunch : ∀ (A : SymplecticSpace n) (s : ℝ), s ≠ 0 → LaunchAgreement f g A.val s)
    {p V : ℝ → GroupedRealMatrix n} (hp : IsPath p 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p (V t) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, HasDefiniteChartJet (p t, V t)) : f n p = g n p := by
  let P := asPath p hp
  have hloc (t : I) : ∀ᶠ u in 𝓝 t, f n (matrixPath (P.subpath t u)) = g n (matrixPath (P.subpath t u)) := by
    have hCP : Continuous (fun v : I => (P v).val) := continuous_subtype_val.comp P.continuous
    rcases hj (t : ℝ) t.2 with h | ⟨B, hc, hsign⟩
    · have hnonfixed : ∀ᶠ u in 𝓝 t, ((P u).val - 1).det ≠ 0 :=
        (hCP.sub continuous_const).matrix_det.continuousAt.eventually_ne h
      obtain ⟨ε, hε, hN⟩ := Metric.mem_nhds_iff.mp hnonfixed
      filter_upwards [Metric.ball_mem_nhds t hε] with u hu
      apply rsCore_values_eq_of_nearby_nonfixed hf hg hn (P.subpath t u)
      intro v
      obtain ⟨w, hw, he⟩ := subpath_in_parameter_ball P hu v
      rw [he]
      exact hN hw
    · let Z := cayleyAt B.val ∘ p
      let K := chartJet B.val (p t, V t)
      have hDZ : HasDerivAt Z ((-2 : ℝ) • K) (t : ℝ) := cayleyAt_hasDerivAt_from_jet (hd t t.2) B hc
      have hs : ∃ s : ℝ, s ≠ 0 ∧ StrictlyPositiveMatrix (s • ((-2 : ℝ) • K)) := by
        rcases hsign with hpos | hneg
        · refine ⟨-1, by norm_num, ?_⟩
          rw [smul_smul, show (-1 : ℝ) * (-2) = 2 by norm_num]
          exact strictlyPositiveMatrix_smul hpos (by norm_num)
        · refine ⟨1, one_ne_zero, ?_⟩
          rw [one_smul, show (-2 : ℝ) • K = (2 : ℝ) • (-K) by module]
          exact strictlyPositiveMatrix_smul hneg (by norm_num)
      obtain ⟨s, hs, hpos⟩ := hs
      have hside (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
          ∃ ε > 0, ∀ u : I, u ∈ Metric.ball t ε → 0 < sign * (u.val - t.val) →
            f n (matrixPath (P.subpath t u)) = g n (matrixPath (P.subpath t u)) := by
        let r := sign * s
        have hr : r ≠ 0 := mul_ne_zero (hsign.elim (fun h => h ▸ one_ne_zero) (fun h => h ▸ by norm_num)) hs
        have hsignsq : sign * sign = 1 := hsign.elim (fun h => by rw [h, one_mul]) (fun h => by rw [h]; norm_num)
        obtain ⟨W, hWB, hW, x, hx, hWx, hcomp⟩ := exists_launch_window hf hg hn (A := P t) B hc hr
        let F (z : ℝ) := Z ((t : ℝ) + sign * z)
        have hF : HasDerivAt F (sign • ((-2 : ℝ) • K)) 0 := by
          have hD : HasDerivAt (fun z : ℝ => (t : ℝ) + sign * z) sign 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_mul sign).const_add t.val
          exact hDZ.scomp_of_eq 0 hD (by simp)
        have hpos' : StrictlyPositiveMatrix (r • (sign • ((-2 : ℝ) • K))) := by
          rw [smul_smul, show r * sign = s by dsimp only [r]; rw [mul_comm sign s, mul_assoc, hsignsq, mul_one]]
          exact hpos
        have hnear := eventually_signed_positive_change hF hpos'
        obtain ⟨δ, hδ, hδP⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
        have hCut : ∀ᶠ u in 𝓝 t, ((P u).val - B.val).det ≠ 0 :=
          (hCP.sub continuous_const).matrix_det.continuousAt.eventually_ne hc
        have hZT : ContinuousAt (fun u : I => Z u.val) t := by
          exact hDZ.continuousAt.comp continuous_subtype_val.continuousAt
        have hxt : x.val = Z t.val := hx
        have hN := hCut.and (hZT (hW.mem_nhds (show Z t ∈ W.region by rw [← hxt]; exact x.2.1)))
        obtain ⟨a, ha, hA⟩ := Metric.mem_nhds_iff.mp hN
        refine ⟨min a δ, lt_min ha hδ, fun u hu hside => ?_⟩
        have hu' : u ∈ Metric.ball t a := Metric.mem_ball.mpr ((Metric.mem_ball.mp hu).trans_le (min_le_left _ _))
        have huδ : dist u.val t.val < δ := (Metric.mem_ball.mp hu).trans_le (min_le_right _ _)
        have hsδ : sign * (u.val - t.val) ∈ Ioc 0 δ := by
          exact ⟨hside, (calc
            _ ≤ |sign * (u.val - t.val)| := le_abs_self _
            _ = dist u.val t.val := by rw [abs_mul, show |sign| = 1 from hsign.elim
              (fun h => by simp [h]) (fun h => by simp [h]), one_mul, Real.dist_eq]
            _ ≤ δ := huδ.le)⟩
        have hposU : StrictlyPositiveMatrix (r • (Z u.val - Z t.val)) := by
          have he : t.val + sign * (sign * (u.val - t.val)) = u.val := by
            rw [← mul_assoc, hsignsq, one_mul, add_sub_cancel]
          have hh := hδP hsδ
          change StrictlyPositiveMatrix (r • (Z (t.val + sign * (0 + sign * (u.val - t.val))) - Z (t.val + sign * 0))) at hh
          simpa only [zero_add, mul_zero, add_zero, he] using hh
        let y : W.Coordinate := ⟨Z u.val, (hA hu').2, cayleyAt_symmetric (P u).property B.2.1 (hA hu').1⟩
        have hcomp' := (hcomp y (by simpa only [y, hxt] using hposU)).mp (hLaunch (P t) r hr)
        have hcutWin (v : I) : (((P.subpath t u) v).val - W.cut.val).det ≠ 0 ∧
            cayleyAt W.cut.val ((P.subpath t u) v).val ∈ W.region := by
          obtain ⟨w, hw, he⟩ := subpath_in_parameter_ball P hu' v
          rw [he, hWB]
          exact hA hw
        have hx' : x.val = cayleyAt W.cut.val (P t).val := by simpa only [hWB] using hx
        have hy' : y.val = cayleyAt W.cut.val (P u).val := by rw [hWB]; rfl
        exact (W.pathValue_of_path hf hn (P.subpath t u) hcutWin x y hx' hy').trans
          (hcomp'.trans (W.pathValue_of_path hg hn (P.subpath t u) hcutWin x y hx' hy').symm)
      obtain ⟨a, ha, hA⟩ := hside 1 (Or.inl rfl)
      obtain ⟨b, hb, hB⟩ := hside (-1) (Or.inr rfl)
      filter_upwards [Metric.ball_mem_nhds t (lt_min ha hb)] with u hu
      rcases lt_trichotomy t.val u.val with h | h | h
      · exact hA u ((Metric.mem_ball.mp hu).trans_le (min_le_left _ _)) (by simpa using sub_pos.mpr h)
      · have he : u = t := Subtype.ext h.symm
        subst u
        rw [Path.subpath_self, rsCore_matrixPath_refl hf hn, rsCore_matrixPath_refl hg hn]
      · exact hB u ((Metric.mem_ball.mp hu).trans_le (min_le_right _ _)) (by simpa using sub_pos.mpr h)
  let L (t : I) := f n (matrixPath (P.subpath 0 t)) - g n (matrixPath (P.subpath 0 t))
  have hL : IsLocallyConstant L := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [hloc t] with u hu
    have H := Path.Homotopy.subpathTransSubpath P 0 t u
    have h₁ := rsCore_matrixPath_homotopic hf hn ⟨H⟩
    have h₂ := rsCore_matrixPath_homotopic hg hn ⟨H⟩
    rw [rsCore_matrixPath_trans hf hn] at h₁
    rw [rsCore_matrixPath_trans hg hn] at h₂
    dsimp only [L]
    linarith
  have he := hL.apply_eq_of_preconnectedSpace 0 1
  have heq : Set.EqOn (matrixPath (P.subpath 0 1)) p (Icc (0 : ℝ) 1) := by
    rw [Path.subpath_zero_one]
    intro t ht
    simpa only [matrixPath, Path.extend_apply _ ht, Path.cast_coe] using matrixPath_asPath hp ht
  have h₁ := rsCore_congr hf hn (matrixPath_isPath (P.subpath 0 1)) hp heq
  have h₂ := rsCore_congr hg hn (matrixPath_isPath (P.subpath 0 1)) hp heq
  have he' : f n (matrixPath (P.subpath 0 0)) - g n (matrixPath (P.subpath 0 0)) =
      f n (matrixPath (P.subpath 0 1)) - g n (matrixPath (P.subpath 0 1)) := he
  rw [Path.subpath_self, rsCore_matrixPath_refl hf hn, rsCore_matrixPath_refl hg hn, h₁, h₂] at he'
  exact sub_eq_zero.mp (by simpa only [sub_zero] using he'.symm)

end LaunchValues

section LaunchProduct

private theorem rotatingPath_symplecticSum {n m : ℕ} (A : GroupedRealMatrix n) (B : GroupedRealMatrix m)
    (s t : ℝ) : rotatingPath (symplecticSum A B) s t =
      symplecticSum (rotatingPath A s t) (rotatingPath B s t) := by
  let φ := symplecticSumHom n m
  have hc : Continuous φ := by
    change Continuous (fun z : GroupedRealMatrix n × GroupedRealMatrix m => φ z)
    have h : (fun z => φ z) = (fun z => symplecticSum z.1 z.2) := by
      funext z
      exact symplecticSumHom_apply z.1 z.2
    rw [h]
    exact continuous_symplecticSum
  have he : NormedSpace.exp ((t * s) • canonicalJ (n + m)) =
      φ (NormedSpace.exp ((t * s) • canonicalJ n), NormedSpace.exp ((t * s) • canonicalJ m)) := by
    calc
      _ = NormedSpace.exp (φ ((t * s) • canonicalJ n, (t * s) • canonicalJ m)) := by
        apply congrArg NormedSpace.exp
        change (t * s) • canonicalJ (n + m) = symplecticSumHom n m ((t * s) • canonicalJ n, (t * s) • canonicalJ m)
        rw [← symplecticSumHom_smul, symplecticSumHom_canonicalJ]
      _ = φ (NormedSpace.exp (((t * s) • canonicalJ n), ((t * s) • canonicalJ m))) := (NormedSpace.map_exp φ hc _).symm
      _ = _ := congrArg φ (Prod.ext (Prod.fst_exp _) (Prod.snd_exp _))
  simp only [rotatingPath, exponentialPath, jMatrix_eq, mul_smul_comm, mul_one, smul_smul, he,
    ← symplecticSumHom_apply]
  exact (map_mul φ _ _).symm

private theorem launchAgreement_product_iff {n m : ℕ} {f g : RsFamily}
    (hf : RsSixAxioms f) (hg : RsSixAxioms g) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {A : GroupedRealMatrix n} {B : GroupedRealMatrix m} (hA : IsSymplectic A) (hB : IsSymplectic B)
    {s : ℝ} (h : LaunchAgreement f g B s) :
    LaunchAgreement f g (symplecticSum A B) s ↔ LaunchAgreement f g A s := by
  have he (j : RsFamily) (hj : RsSixAxioms j) (r : ℝ) :
      j (n + m) (rotatingPath (symplecticSum A B) (-s * r)) =
        j n (rotatingPath A (-s * r)) + j m (rotatingPath B (-s * r)) := by
    rw [show rotatingPath (symplecticSum A B) (-s * r) = fun t =>
      symplecticSum (rotatingPath A (-s * r) t) (rotatingPath B (-s * r) t) from
      funext (rotatingPath_symplecticSum A B (-s * r))]
    exact hj.2.1 n m hn hm _ _ (rotatingPath_isPath hA _) (rotatingPath_isPath hB _)
  unfold LaunchAgreement at h ⊢
  constructor
  · intro hh
    filter_upwards [h, hh] with r hr hR
    rw [he f hf, he g hg, hr] at hR
    exact add_right_cancel hR
  · intro hh
    filter_upwards [h, hh] with r hr hR
    rw [he f hf, he g hg, hr, hR]

private theorem launchAgreement_nonfixed {n : ℕ} {f g : RsFamily} (hf : RsCore f) (hg : RsCore g)
    (hn : 1 ≤ n) {A : GroupedRealMatrix n} (hA : IsSymplectic A) (hD : (A - 1).det ≠ 0) (s : ℝ) :
    LaunchAgreement f g A s := by
  let F := rotatingPath A (-s)
  have hc : Continuous fun t => (F t - 1).det := ((rotatingPath_continuous A (-s)).sub continuous_const).matrix_det
  have hne : (fun t => (F t - 1).det) 0 ≠ 0 := by dsimp only [F]; rwa [rotatingPath_zero]
  obtain ⟨ε, hε, hN⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds
    (hc.continuousAt.eventually_ne hne))
  unfold LaunchAgreement
  filter_upwards [Ioc_mem_nhdsGT hε] with r hr
  have h0 : 0 < r := hr.1
  let p := rotatingPath A (-s * r)
  have hp := rotatingPath_isPath hA (-s * r)
  have hnz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (p t - 1).det ≠ 0 := by
    have he : p t = F (r * t) := by
      change rotatingPath A (-s * r) t = rotatingPath A (-s) (r * t)
      rw [rotatingPath_rescale A (-s * r) t, rotatingPath_rescale A (-s) (r * t), mul_assoc]
    rw [he]
    exact hN ⟨mul_nonneg h0.le ht.1, (mul_le_of_le_one_right h0.le ht.2).trans hr.2⟩
  have hzero {j : RsFamily} (hj : RsCore j) : j n p = 0 := by
    apply hj.2.2.2 n hn p hp 0
    intro t ht
    rw [Submodule.finrank_eq_zero]
    exact not_not.mp (mt crossingSpace_ne_bot_iff.mp (hnz t ht))
  exact (hzero hf).trans (hzero hg).symm

open scoped Matrix.Norms.L2Operator in
private theorem eventually_smallSymmetric {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ S in 𝓝 (0 : GroupedRealMatrix n), S.transpose = S → IsSmallSymmetric S := by
  letI : Nonempty (Coord n) := ⟨Sum.inl ⟨0, hn⟩⟩
  let G : SeminormedAddGroup (CMat n) :=
    Matrix.instL2OpNormedAddCommGroup.toNormedAddGroup.toSeminormedAddGroup
  let normOp : CMat n → ℝ := @norm _ G.toNorm
  have hcN : Continuous normOp := @continuous_norm _ G
  have hc : Continuous (fun S : GroupedRealMatrix n => normOp (complexify S)) :=
    hcN.comp continuous_complexify
  have hzero : complexify (0 : GroupedRealMatrix n) = (0 : CMat n) :=
    RingHom.map_zero Complex.ofRealHom.mapMatrix
  have hNormZero : normOp 0 = 0 := @norm_zero _ G
  have h0 : normOp (complexify (0 : GroupedRealMatrix n)) < 2 * Real.pi := by
    rw [hzero, hNormZero]
    positivity
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds h0)] with S hS
  intro hs
  refine ⟨hs, fun z hz => ?_⟩
  have hz' : z ∈ spectrum ℂ (complexify S) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots (complexify S).charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  exact (spectrum.norm_le_norm_of_mem hz').trans_lt hS

private theorem launchAgreement_one {n : ℕ} {f g : RsFamily} (hf : RsSixAxioms f) (hg : RsSixAxioms g)
    (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) : LaunchAgreement f g (1 : GroupedRealMatrix n) s := by
  have hcont : Continuous (fun r : ℝ => (-s * r) • (1 : GroupedRealMatrix n)) := by fun_prop
  have h : Tendsto (fun r : ℝ => (-s * r) • (1 : GroupedRealMatrix n)) (𝓝 0) (𝓝 0) := by
    have h' := hcont.continuousAt (x := (0 : ℝ)).tendsto
    simpa only [mul_zero, zero_smul] using h' 
  have hp : ∀ᶠ r in 𝓝 (0 : ℝ), ((-s * r) • (1 : GroupedRealMatrix n)).transpose = (-s * r) • 1 →
      IsSmallSymmetric ((-s * r) • (1 : GroupedRealMatrix n)) := h.eventually (eventually_smallSymmetric hn)
  have hp' : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), IsSmallSymmetric ((-s * r) • (1 : GroupedRealMatrix n)) :=
    (hp.filter_mono nhdsWithin_le_nhds).mono fun r hr => hr (by simp [Matrix.transpose_smul])
  unfold LaunchAgreement
  filter_upwards [hp', self_mem_nhdsWithin] with r hr hpr
  have hd : ((-s * r) • (1 : GroupedRealMatrix n)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr hs) (ne_of_gt (show 0 < r from hpr)))
  have h₁ := hf.2.2.1 n hn _ hr hd
  have h₂ := hg.2.2.1 n hn _ hr hd
  have he : rotatingPath (1 : GroupedRealMatrix n) (-s * r) = exponentialPath ((-s * r) • (1 : GroupedRealMatrix n)) :=
    funext fun t => one_mul _
  rw [he]
  exact h₁.trans h₂.symm

end LaunchProduct

section ShearTransfer

open Matrix

private def transferColumns (n : ℕ) (t : ℝ) : Matrix (Coord n ⊕ Coord n) (Coord n) ℝ :=
  fromRows (fromBlocks ((1 - t) • 1) 0 0 1) (fromBlocks 0 0 (t • 1) 0)

private theorem transferColumns_leftInverse (n : ℕ) (t : ℝ) :
    ∃ L : Matrix (Coord n) (Coord n ⊕ Coord n) ℝ, L * transferColumns n t = 1 := by
  refine ⟨fromCols 1 (fromBlocks 0 1 0 0), ?_⟩
  rw [transferColumns, fromCols_mul_fromRows, one_mul, fromBlocks_multiply]
  simp only [zero_mul, mul_zero, one_mul, add_zero, zero_add]
  rw [fromBlocks_add, ← fromBlocks_one]
  simp only [add_zero, ← add_smul, sub_add_cancel, one_smul]

private def transportSymmetric {n : ℕ} (t : ℝ) (S : GroupedRealMatrix n) : GroupedRealMatrix (n + n) :=
  reindex (symplecticSumCoords n n) (symplecticSumCoords n n)
    (transferColumns n t * S * (transferColumns n t).transpose)

private theorem transportSymmetric_continuous {n : ℕ} :
    Continuous (fun z : ℝ × GroupedRealMatrix n => transportSymmetric z.1 z.2) := by
  have hc : Continuous (transferColumns n) := by
    unfold transferColumns
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    rcases i with (i | i) | (i | i) <;> rcases j with j | j <;>
      simp only [fromRows_apply_inl, fromRows_apply_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply] <;> fun_prop
  unfold transportSymmetric
  apply Continuous.matrix_reindex
  exact ((hc.comp continuous_fst).matrix_mul continuous_snd).matrix_mul (hc.comp continuous_fst).matrix_transpose

private theorem transportSymmetric_transpose {n : ℕ} (t : ℝ) {S : GroupedRealMatrix n}
    (hS : S.transpose = S) : (transportSymmetric t S).transpose = transportSymmetric t S := by
  rw [transportSymmetric, transpose_reindex, transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]

private theorem transportSymmetric_rank {n : ℕ} (t : ℝ) (S : GroupedRealMatrix n) :
    (transportSymmetric t S).rank = S.rank := by
  let F := transferColumns n t
  obtain ⟨L, hL⟩ := transferColumns_leftInverse n t
  change L * F = 1 at hL
  have hLT : F.transpose * L.transpose = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose hL
  have hBack : L * (F * S * F.transpose) * L.transpose = S := by
    calc
      _ = (L * F) * S * (F.transpose * L.transpose) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, hLT, one_mul, mul_one]
  rw [transportSymmetric, rank_reindex]
  exact le_antisymm ((rank_mul_le_left (F * S) F.transpose).trans (rank_mul_le_right F S))
    (calc S.rank = (L * (F * S * F.transpose) * L.transpose).rank := congrArg Matrix.rank hBack.symm
          _ ≤ (F * S * F.transpose).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

private theorem transportSymmetric_zero {n : ℕ} (S : GroupedRealMatrix n) :
    transportSymmetric 0 S = symplecticSum S (0 : GroupedRealMatrix n) := by
  have hF : transferColumns n 0 = fromRows (1 : GroupedRealMatrix n) (0 : GroupedRealMatrix n) := by
    simp [transferColumns, fromBlocks_one, fromBlocks_zero]
  rw [transportSymmetric, hF, transpose_fromRows, fromRows_mul, one_mul, zero_mul, transpose_one, transpose_zero,
    fromRows_mul_fromCols, mul_one, mul_zero, zero_mul, ← symplecticSumHom_apply]
  simp only [zero_mul]
  rfl

private theorem transportSymmetric_one {n : ℕ} {S : GroupedRealMatrix n} (hS : S.transpose = S) :
    ∃ B : Matrix (Fin (n + n)) (Fin (n + n)) ℝ, B.transpose = B ∧
      transportSymmetric 1 S = fromBlocks 0 0 0 B := by
  let X := transportSymmetric 1 S
  have ht : X.transpose = X := transportSymmetric_transpose 1 hS
  have hz (i : Fin (n + n)) (j : Coord (n + n)) : X (Sum.inl i) j = 0 := by
    let E := symplecticSumCoords n n
    have hrow (k : Coord n) : transferColumns n 1 (E.symm (Sum.inl i)) k = 0 := by
      cases hi : (finSumFinEquiv (m := n) (n := n)).symm i <;>
        cases k <;>
        simp [transferColumns, E, symplecticSumCoords, Equiv.sumSumSumComm,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, hi, Matrix.fromBlocks, Matrix.zero_apply]
    change (transferColumns n 1 * S * (transferColumns n 1).transpose) (E.symm (Sum.inl i)) (E.symm j) = 0
    simp [mul_apply, hrow]
  have hcol (i : Coord (n + n)) (j : Fin (n + n)) : X i (Sum.inl j) = 0 := by
    rw [← ht]
    exact hz j i
  let B := X.toBlocks₂₂
  refine ⟨B, ?_, ?_⟩
  · ext i j
    exact congrFun (congrFun ht (Sum.inr i)) (Sum.inr j)
  · ext (i | i) (j | j)
    · exact hz i _
    · exact hz i _
    · exact hcol _ j
    · rfl

private theorem transportSymmetric_at_zero_matrix {n : ℕ} (t : ℝ) :
    transportSymmetric t (0 : GroupedRealMatrix n) = 0 := by simp [transportSymmetric]

private theorem nullity_transportSymmetric {n : ℕ} {S : GroupedRealMatrix n} (hS : S.transpose = S)
    (t : ℝ) :
    Module.finrank ℝ (transportSymmetric t S).toQuadraticForm'.radical =
      Module.finrank ℝ (transportSymmetric 0 S).toQuadraticForm'.radical := by
  rw [matrixQuadratic_radical (transportSymmetric_transpose t hS),
    matrixQuadratic_radical (transportSymmetric_transpose 0 hS)]
  have ht := (Matrix.toLin' (transportSymmetric t S)).finrank_range_add_finrank_ker
  have h0 := (Matrix.toLin' (transportSymmetric 0 S)).finrank_range_add_finrank_ker
  have h : Module.finrank ℝ (Matrix.toLin' (transportSymmetric t S)).range =
      Module.finrank ℝ (Matrix.toLin' (transportSymmetric 0 S)).range := by
    change (transportSymmetric t S).rank = (transportSymmetric 0 S).rank
    rw [transportSymmetric_rank, transportSymmetric_rank]
  omega

end ShearTransfer

section ShearModels

private def expModel {n : ℕ} (S : GroupedRealMatrix n) : GroupedRealMatrix n :=
  NormedSpace.exp (canonicalJ n * S)

private theorem expModel_analytic {n : ℕ} (S : GroupedRealMatrix n) : AnalyticAt ℝ expModel S := by
  have hlin : AnalyticAt ℝ (fun A : GroupedRealMatrix n => canonicalJ n * A) S := analyticAt_const.mul analyticAt_id
  have he := NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ) (canonicalJ n * S)
    (by rw [Metric.mem_eball, NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  exact he.comp hlin

private theorem expModel_continuous {n : ℕ} : Continuous (expModel (n := n)) :=
  continuous_iff_continuousAt.mpr fun S => (expModel_analytic S).continuousAt

private theorem expModel_symplectic {n : ℕ} {S : GroupedRealMatrix n} (hS : S.transpose = S) :
    IsSymplectic (expModel S) := by
  have h := exponentialPath_symplectic hS 1
  simpa only [exponentialPath, one_smul, jMatrix_eq, expModel] using h

private theorem expModel_smul {n : ℕ} (S : GroupedRealMatrix n) (t : ℝ) :
    expModel (t • S) = exponentialPath S t := by simp [expModel, exponentialPath, jMatrix_eq, mul_smul_comm]

private theorem exp_eq_one_add_of_sq_zero {n : ℕ} (N : GroupedRealMatrix n) (hN : N * N = 0) :
    NormedSpace.exp N = 1 + N := by
  rw [NormedSpace.exp_eq_tsum_rat]
  change (∑' j : ℕ, ((j.factorial : ℚ)⁻¹) • N ^ j) = _
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ]
  · intro i hi
    have h := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, pow_two, hN, zero_mul, smul_zero]

private def shearModel {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : GroupedRealMatrix n :=
  Matrix.fromBlocks 0 0 0 B

private theorem shearModel_exp {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    exponentialPath (shearModel B) t = shear ((-t) • B) := by
  have hJ : jMatrix n * shearModel B = shearNilpotent (-B) := by
    rw [jMatrix_eq]
    simp [canonicalJ, shearModel, shearNilpotent, Matrix.fromBlocks_multiply]
  have hN : t • shearNilpotent (-B) = shearNilpotent ((-t) • B) := by
    simp [shearNilpotent, Matrix.fromBlocks_smul, smul_neg, neg_smul]
  rw [exponentialPath, hJ, hN, exp_eq_one_add_of_sq_zero _ (shearNilpotent_squared _), shear_eq_one_add_nilpotent]

private theorem expModel_triangle {n : ℕ} {S T : GroupedRealMatrix n}
    (hS : S.transpose = S) (hT : T.transpose = T) :
    let p := exponentialPath S
    let q := fun t : ℝ => expModel (S + t • T)
    IsPath q 1 ∧ p 1 = q 0 ∧
    FixedHomotopic (catenate p q) (exponentialPath (S + T)) 1 := by
  dsimp only
  have hs (a b : ℝ) : (a • S + b • T).transpose = a • S + b • T := by simp [Matrix.transpose_smul, hS, hT]
  have hq : IsPath (fun t : ℝ => expModel (S + t • T)) 1 := by
    refine ⟨(expModel_continuous.comp (show Continuous (fun t : ℝ => S + t • T) by fun_prop)).continuousOn, ?_⟩
    intro t ht
    exact expModel_symplectic (by simpa using hs 1 t)
  have he : exponentialPath S 1 = expModel (S + (0 : ℝ) • T) := by simp [expModel_smul, exponentialPath, expModel, jMatrix_eq]
  refine ⟨hq, he, ?_⟩
  let v (t : ℝ) := if t ≤ 1 / 2 then (2 * t) • S else S + (2*t - 1) • T
  let w (t : ℝ) := t • (S + T)
  have hv : Continuous v := by
    apply Continuous.if_le (f' := fun t : ℝ => (2*t) • S) (g' := fun t : ℝ => S + (2*t-1) • T)
      (by fun_prop) (by fun_prop) continuous_id continuous_const
    intro t ht
    change t = (1 / 2 : ℝ) at ht
    rw [ht]
    norm_num
  have hw : Continuous w := by unfold w; fun_prop
  let M (st : ℝ × ℝ) := AffineMap.lineMap (v st.2) (w st.2) st.1
  have hM : Continuous M := by
    simp only [M, AffineMap.lineMap_apply_module]
    fun_prop
  refine ⟨expModel ∘ M, (expModel_continuous.comp hM).continuousOn, ?_, ?_, ?_⟩
  · intro s _ t _
    apply expModel_symplectic
    simp only [M, AffineMap.lineMap_apply_module, Matrix.transpose_add, Matrix.transpose_smul, v, w, hS, hT]
    split_ifs <;> simp [Matrix.transpose_add, Matrix.transpose_smul, hS, hT]
  · intro t ht
    change expModel (AffineMap.lineMap (v t) (w t) 0) = _ ∧
      expModel (AffineMap.lineMap (v t) (w t) 1) = _
    rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, ← expModel_smul]
    refine ⟨?_, rfl⟩
    simp only [v, catenate]
    split_ifs
    · exact expModel_smul S _
    · rfl
  · intro s hs'
    change expModel (AffineMap.lineMap (v 0) (w 0) s) = _ ∧ expModel (AffineMap.lineMap (v 1) (w 1) s) = _
    have h0 : v 0 = w 0 := by norm_num [v, w]
    have h1 : v 1 = w 1 := by norm_num [v, w]
    rw [h0, h1, AffineMap.lineMap_same, AffineMap.lineMap_same]
    constructor <;> norm_num [w, catenate, expModel_smul, expModel, exponentialPath]

private theorem cayleyAt_analytic {n : ℕ} {A B : GroupedRealMatrix n} (h : (A - B).det ≠ 0) :
    AnalyticAt ℝ (cayleyAt B) A := by
  have hlin : AnalyticAt ℝ (fun X : GroupedRealMatrix n => X - B) A := analyticAt_id.sub analyticAt_const
  have hInv := (analyticAt_matrix_nonsing_inv h).comp (f := fun X : GroupedRealMatrix n => X - B) hlin
  exact analyticAt_const.mul ((analyticAt_id.add (analyticAt_const (v := B))).mul hInv)

private theorem eventually_invertible_signed_shift {n : ℕ} {S : GroupedRealMatrix n}
    (hS : S.transpose = S) {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (S + r • (c • (1 : GroupedRealMatrix n))).det ≠ 0 := by
  let Q (r : ℝ) := S + r • (c • (1 : GroupedRealMatrix n))
  have hd : HasDerivAt Q (c • (1 : GroupedRealMatrix n)) 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (c • (1 : GroupedRealMatrix n))).const_add S).congr_deriv (one_smul ℝ _)
  have hreg (v : Coord n → ℝ) (hv : Q 0 *ᵥ v = 0)
      (h : ∀ w : Coord n → ℝ, w ᵥ* Q 0 = 0 → w ⬝ᵥ (c • (1 : GroupedRealMatrix n)) *ᵥ v = 0) : v = 0 := by
    have hv0 : S *ᵥ v = 0 := by simpa only [Q, zero_smul, add_zero] using hv
    have hleft : v ᵥ* Q 0 = 0 := by
      rw [show Q 0 = S from by simp [Q], ← Matrix.mulVec_transpose, hS, hv0]
    have he := h v hleft
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at he
    exact dotProduct_self_eq_zero.mp (he.resolve_left hc)
  have ht := matrix_crossing_isolated (s := univ) hd.hasDerivWithinAt hreg
  have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), (Q x).det ≠ 0 := by simpa only [Set.compl_eq_univ_diff] using ht
  exact hne.filter_mono (nhdsGT_le_nhdsNE _)

private theorem signed_rotation_derivative {n : ℕ} {A : GroupedRealMatrix n} (hA : IsSymplectic A)
    (B : SymplecticCut n) (hAB : (A - B.val).det ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    ∃ V, HasDerivAt (cayleyAt B.val ∘ rotatingPath A (-s)) V 0 ∧ StrictlyPositiveMatrix (s • V) := by
  obtain ⟨V, hV, hpos⟩ := rotation_chart_positive_at_source hA B hAB
  have hr : HasDerivAt (fun t : ℝ => s * t) s 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
  have h := hV.scomp_of_eq 0 hr (show (0 : ℝ) = s * 0 by simp)
  have he : (cayleyAt B.val ∘ rotatingPath A (-1)) ∘ (fun t : ℝ => s * t) =
      cayleyAt B.val ∘ rotatingPath A (-s) := by
    funext t
    simp only [Function.comp_apply]
    rw [rotatingPath_rescale A (-1) (s * t), rotatingPath_rescale A (-s) t]
    simp [mul_assoc]
  rw [he] at h
  refine ⟨s • V, h, ?_⟩
  rw [smul_smul]
  exact strictlyPositiveMatrix_smul hpos (mul_self_pos.mpr hs)

set_option maxHeartbeats 1200000 in
private theorem eventually_launchAgreement_small_shear {n : ℕ} {f g : RsFamily}
    (hf : RsSixAxioms f) (hg : RsSixAxioms g) (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    ∀ᶠ S in 𝓝 (0 : GroupedRealMatrix n), ∀ B : Matrix (Fin n) (Fin n) ℝ,
      B.transpose = B → S = shearModel B → LaunchAgreement f g (expModel S) s := by
  let b := minusOneCut n
  let D : GroupedRealMatrix n := (-s) • 1
  let E := expModel (n := n)
  let F := cayleyAt b.val ∘ E
  have hE0 : E 0 = 1 := by simp [E, expModel, NormedSpace.exp_zero]
  have hb0 : (E 0 - b.val).det ≠ 0 := by rw [hE0]; exact b.2.2
  have hdet : ∀ᶠ S in 𝓝 (0 : GroupedRealMatrix n), (E S - b.val).det ≠ 0 :=
    ((expModel_continuous.sub (continuous_const (y := b.val))).matrix_det).continuousAt.eventually_ne hb0
  have hF (S : GroupedRealMatrix n) (h : (E S - b.val).det ≠ 0) : AnalyticAt ℝ F S :=
    (cayleyAt_analytic h).comp (expModel_analytic S)
  have hL (S : GroupedRealMatrix n) (h : AnalyticAt ℝ F S) :
      HasDerivAt (fun r : ℝ => F (S + r • D)) (fderiv ℝ F S D) 0 := by
    have hd : HasDerivAt (fun r : ℝ => S + r • D) D 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).smul_const D).const_add S).congr_deriv (one_smul ℝ D)
    have h0 : S + (0 : ℝ) • D = S := by rw [zero_smul, add_zero]
    have hf' := h.differentiableAt.hasFDerivAt
    have hA : HasFDerivAt F (fderiv ℝ F S) (S + (0 : ℝ) • D) := h0.symm ▸ hf'
    have hD := hA.comp_hasDerivAt 0 hd
    exact hD
  obtain ⟨V, hV, hpos⟩ := signed_rotation_derivative (A := (1 : GroupedRealMatrix n)) (by simp [IsSymplectic]) b b.2.2 hs
  have hpos₀ : StrictlyPositiveMatrix (s • (fderiv ℝ F 0 D)) := by
    have h := hL 0 (hF 0 hb0)
    have he : (fun r : ℝ => F (0 + r • D)) = cayleyAt b.val ∘ rotatingPath 1 (-s) := by
      funext t
      change cayleyAt b.val (expModel (0 + t • D)) = cayleyAt b.val (rotatingPath 1 (-s) t)
      rw [zero_add, expModel_smul]
      simp [rotatingPath, E, D]
    rw [he] at h
    exact (h.unique hV).symm ▸ hpos
  have hcont : ContinuousAt (fun S => s • (fderiv ℝ F S D)) (0 : GroupedRealMatrix n) := by
    have h := (hF 0 hb0).contDiffAt (n := 1)
    have hc := (h.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := D))
    exact (show Continuous (fun X : GroupedRealMatrix n => s • X) by fun_prop).continuousAt.comp hc
  have hposS := hcont (isOpen_strictlyPositiveMatrix.mem_nhds hpos₀)
  obtain ⟨U, hUsmall, hUo, hU0⟩ := mem_nhds_iff.mp (eventually_smallSymmetric hn)
  filter_upwards [hdet, hposS, hUo.mem_nhds hU0] with S hSdet hSpos hSU
  intro B hB hSB
  have hSsym : S.transpose = S := by rw [hSB]; simp [shearModel, Matrix.fromBlocks_transpose, hB]
  let A : SymplecticSpace n := ⟨E S, expModel_symplectic hSsym⟩
  obtain ⟨W, hWb, hW, x, hx, hAx, hcomp⟩ := exists_launch_window hf.1 hg.1 hn (A := A) b hSdet hs
  let q (r : ℝ) := E (S + r • D)
  have hq0 : q 0 = A.val := by simp [q, A]
  have hqc : Continuous q := expModel_continuous.comp (show Continuous (fun r : ℝ => S + r • D) by fun_prop)
  have hqcut : ∀ᶠ r in 𝓝 (0 : ℝ), (q r - b.val).det ≠ 0 :=
    ((hqc.sub (continuous_const (y := b.val))).matrix_det).continuousAt.eventually_ne
      (show (q 0 - b.val).det ≠ 0 by rwa [hq0])
  have hc : ContinuousAt (cayleyAt b.val ∘ q) 0 :=
    (continuousAt_cayleyAt (show (q 0 - b.val).det ≠ 0 by rwa [hq0])).comp hqc.continuousAt
  have hin : ∀ᶠ r in 𝓝 (0 : ℝ), cayleyAt b.val (q r) ∈ W.region :=
    hc (hW.mem_nhds (show cayleyAt b.val (q 0) ∈ W.region by rw [hq0, ← hx]; exact x.2.1))
  obtain ⟨δ, hδ, hδJ⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds (hqcut.and hin))
  have hss : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsSmallSymmetric (S + r • D) := by
    have hC : ContinuousAt (fun r : ℝ => S + r • D) 0 := by fun_prop
    have hh : Tendsto (fun r : ℝ => S + r • D) (𝓝 0) (𝓝 S) := by simpa using hC.tendsto
    have hz : ∀ᶠ r in 𝓝 (0 : ℝ), S + r • D ∈ U := hh (hUo.mem_nhds hSU)
    exact (hz.filter_mono nhdsWithin_le_nhds).mono fun r hr => hUsmall hr (by simp [D, Matrix.transpose_add, Matrix.transpose_smul, hSsym])
  have hjpos := eventually_signed_positive_change (hL S (hF S hSdet)) (show StrictlyPositiveMatrix (s • fderiv ℝ F S D) from hSpos)
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 δ := Ioc_mem_nhdsGT hδ
  obtain ⟨r, hp, hns, hsmall, hJ⟩ := (hnear.and
    ((eventually_invertible_signed_shift hSsym (neg_ne_zero.mpr hs)).and (hss.and hjpos))).exists
  have hTs : (r • D).transpose = r • D := by simp [D, Matrix.transpose_smul]
  obtain ⟨hLp, hEq, hT⟩ := expModel_triangle hSsym hTs
  let q' (t : ℝ) := E (S + t • (r • D))
  have hq' (t : ℝ) : q' t = q (r * t) := by simp [q, q', smul_smul, mul_comm t r]
  have hqW (t : I) : ((q' t) - W.cut.val).det ≠ 0 ∧ cayleyAt W.cut.val (q' t) ∈ W.region := by
    rw [hWb, hq']
    exact hδJ ⟨mul_nonneg hp.1.le t.2.1, (mul_le_of_le_one_right hp.1.le t.2.2).trans hp.2⟩
  let y : W.Coordinate := ⟨cayleyAt b.val (q' 1), (hWb ▸ hqW 1).2,
    cayleyAt_symmetric (hLp.2 1 unitInterval.one_mem) b.2.1 (hWb ▸ hqW 1).1⟩
  have hKPos : StrictlyPositiveMatrix (s • (y.val - x.val)) := by
    rw [hx]
    change StrictlyPositiveMatrix (s • (cayleyAt b.val (q' 1) - cayleyAt b.val (E S)))
    rw [hq', mul_one]
    simpa only [F, q, Function.comp_apply, zero_add, zero_smul, add_zero] using hJ
  apply (hcomp y hKPos).mpr
  have hValues {j : RsFamily} (hj : RsSixAxioms j) :
      W.pathValue j x y = j n (exponentialPath (S + r • D)) - j n (exponentialPath S) := by
    have hpS := exponentialPath_isPath hSsym
    have hpT := exponentialPath_isPath hsmall.1
    have hNe := hj.1.2.1 n hn _ _ (catenate_isPath hpS hLp hEq) hpT hT
    rw [hj.1.2.2.1 n hn _ q' hpS hLp hEq] at hNe
    have hX : x.val = cayleyAt W.cut.val (q' 0) := by rw [hWb]; simpa [q'] using hx
    have hY : y.val = cayleyAt W.cut.val (q' 1) := by rw [hWb]
    have hc := W.pathValue_of_path hj.1 hn (asPath q' hLp) hqW x y hX hY
    have hC := rsCore_congr hj.1 hn (matrixPath_isPath (asPath q' hLp)) hLp (matrixPath_asPath hLp)
    linarith
  have hEqS : f n (exponentialPath S) = g n (exponentialPath S) := by
    rw [hSB, show exponentialPath (shearModel B) = fun t => shear ((-t) • B) from funext (shearModel_exp B)]
    exact (hf.2.2.2 n hn B hB).trans (hg.2.2.2 n hn B hB).symm
  rw [hValues hf, hValues hg, hEqS, hf.2.2.1 n hn _ hsmall hns, hg.2.2.1 n hn _ hsmall hns]

end ShearModels

section LaunchNormalization

private theorem launch_agreement_of_cayley_curve {n : ℕ} {f g : RsFamily} (hf : RsCore f) (hg : RsCore g)
    (hn : 1 ≤ n) (b : SymplecticCut n) (C : ℝ → GroupedRealMatrix n)
    (hC : ContinuousOn C (Icc (0 : ℝ) 1))
    (hCs : ∀ t ∈ Icc (0 : ℝ) 1, (C t).transpose = C t)
    (hCd : ∀ t ∈ Icc (0 : ℝ) 1, (C t - canonicalJ n).det ≠ 0)
    (hCk : ∀ t ∈ Icc (0 : ℝ) 1, Module.finrank ℝ (C t - cayleyAt b.val 1).toQuadraticForm'.radical =
      Module.finrank ℝ (C 0 - cayleyAt b.val 1).toQuadraticForm'.radical)
    {s : ℝ} (hs : s ≠ 0) :
    LaunchAgreement f g (uncayleyAt b.val (C 0)) s ↔ LaunchAgreement f g (uncayleyAt b.val (C 1)) s := by
  have hU : ContinuousOn (uncayleyAt b.val) {X : GroupedRealMatrix n | (X - canonicalJ n).det ≠ 0} :=
    fun X hX => (analyticAt_uncayleyAt b.val hX).continuousAt.continuousWithinAt
  have hp : IsPath (uncayleyAt b.val ∘ C) 1 :=
    ⟨hU.comp hC hCd, fun t ht => (uncayleyAt_symplectic b.2.1 (hCs t ht) (hCd t ht)).1⟩
  have hnull (t : I) : Module.finrank ℝ (crossingSpace false ((asPath _ hp) t).val) =
      Module.finrank ℝ (C 0 - cayleyAt b.val 1).toQuadraticForm'.radical :=
    (uncayleyAt_nullity b (hCs t t.2) (hCd t t.2)).trans (hCk t t.2)
  exact launch_agreement_of_constant_nullity hf hg hn (asPath _ hp) hnull hs

private theorem minusOneCut_sum {n m : ℕ} :
    (minusOneCut (n + m)).val = symplecticSum (minusOneCut n).val (minusOneCut m).val := by
  change (-1 : GroupedRealMatrix (n + m)) = symplecticSum (-1 : GroupedRealMatrix n) (-1 : GroupedRealMatrix m)
  rw [← symplecticSumHom_apply]
  change (-1 : GroupedRealMatrix (n + m)) =
    symplecticSumHom n m (-(1 : GroupedRealMatrix n × GroupedRealMatrix m))
  rw [map_neg, map_one]

private theorem uncayleyAt_stabilization {n : ℕ} {C : GroupedRealMatrix n}
    (hCs : C.transpose = C) (hCd : (C - canonicalJ n).det ≠ 0) :
    uncayleyAt (minusOneCut (n + n)).val (symplecticSum C (0 : GroupedRealMatrix n)) =
      symplecticSum (uncayleyAt (minusOneCut n).val C) (1 : GroupedRealMatrix n) := by
  let b := minusOneCut n
  let A := uncayleyAt b.val C
  have hA := uncayleyAt_symplectic b.2.1 hCs hCd
  have hdet : (symplecticSum A (1 : GroupedRealMatrix n) - (minusOneCut (n + n)).val).det ≠ 0 := by
    rw [minusOneCut_sum, ← symplecticSumHom_apply, ← symplecticSumHom_apply, symplecticSumHom_sub, symplecticSumHom_det]
    exact mul_ne_zero hA.2 b.2.2
  have he : cayleyAt (minusOneCut (n + n)).val (symplecticSum A (1 : GroupedRealMatrix n)) =
      symplecticSum C (0 : GroupedRealMatrix n) := by
    rw [minusOneCut_sum, cayleyAt_symplecticSum hA.2 b.2.2, cayleyAt_uncayleyAt b.2.1 hCs hCd]
    exact congrArg (symplecticSum C) (cayleyAt_minus_one_one n)
  exact he ▸ uncayleyAt_cayleyAt (minusOneCut (n + n)).2.1 hdet

private theorem uncayleyAt_shearModel {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    uncayleyAt (minusOneCut n).val (shearModel B) = expModel ((-2 : ℝ) • shearModel B) := by
  have h : cayleyAt (-1 : GroupedRealMatrix n) (shear ((2 : ℝ) • B)) = shearModel B := by
    have hQ := crossingChart_shear ((2 : ℝ) • B)
    rw [crossingChart, cayleyAt_minus_one_one, sub_zero] at hQ
    have hB : Matrix.fromBlocks 0 0 0 ((2 : ℝ) • B) = (2 : ℝ) • shearModel B := by
      simp [shearModel, Matrix.fromBlocks_smul]
    rw [hB] at hQ
    have he := congrArg (fun S : GroupedRealMatrix n => (-2 : ℝ) • S) hQ
    change (-2 : ℝ) • ((-1 / 2 : ℝ) • cayleyAt (-1) (shear (2 • B))) =
      (-2 : ℝ) • ((-1 / 4 : ℝ) • ((2 : ℝ) • shearModel B)) at he
    simpa only [smul_smul, show (-2 : ℝ) * (-1 / 2) = 1 by norm_num,
      show (-2 : ℝ) * ((-1 / 4) * 2) = 1 by norm_num, one_smul] using he
  have hU := uncayleyAt_cayleyAt (minusOneCut n).2.1 (shear_cut_det_ne_zero ((2 : ℝ) • B))
  change uncayleyAt (-1 : GroupedRealMatrix n) (cayleyAt (-1 : GroupedRealMatrix n) (shear (2 • B))) = _ at hU
  rw [h] at hU
  have hM (c : ℝ) : c • shearModel B = shearModel (c • B) := by
    simp only [shearModel, Matrix.fromBlocks_smul, smul_zero]
  have hEx := shearModel_exp ((-2 : ℝ) • B) 1
  rw [← expModel_smul, one_smul, ← hM (-2), smul_smul, show (-(1 : ℝ)) * (-2) = 2 by norm_num] at hEx
  exact hU.trans hEx.symm

private theorem transportSymmetric_scaled_continuous {n : ℕ} (S : GroupedRealMatrix n) :
    Continuous (fun z : ℝ × ℝ => transportSymmetric z.2 (z.1 • S)) := by
  let g : ℝ × ℝ → ℝ × GroupedRealMatrix n := fun z => (z.2, z.1 • S)
  have hsmul : Continuous (fun z : ℝ × ℝ => z.1 • S) := continuous_fst.smul continuous_const
  have hg : Continuous g := continuous_snd.prodMk hsmul
  change Continuous ((fun z : ℝ × GroupedRealMatrix n => transportSymmetric z.1 z.2) ∘ g)
  exact (transportSymmetric_continuous (n := n)).comp hg

private theorem eventually_transportSymmetric_cut {n : ℕ} (S : GroupedRealMatrix n) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      (transportSymmetric t (r • S) - canonicalJ (n + n)).det ≠ 0 := by
  have hc : Continuous (fun z : ℝ × ℝ => (transportSymmetric z.2 (z.1 • S) - canonicalJ (n + n)).det) :=
    ((transportSymmetric_scaled_continuous S).sub continuous_const).matrix_det
  have hz : (0 - canonicalJ (n + n)).det ≠ 0 := by
    rw [zero_sub, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Matrix.isUnit_det_J (Fin (n + n)) ℝ).ne_zero
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have h0 : (transportSymmetric t ((0 : ℝ) • S) - canonicalJ (n + n)).det ≠ 0 := by
    simpa only [zero_smul, transportSymmetric_at_zero_matrix] using hz
  exact hc.continuousAt.eventually_ne h0

set_option maxHeartbeats 1000000 in
private theorem launchAgreement_unipotent {n : ℕ} {f g : RsFamily} (hf : RsSixAxioms f) (hg : RsSixAxioms g)
    (hn : 1 ≤ n) {A : GroupedRealMatrix n} (hA : IsSymplectic A) (hN : IsNilpotent (A - 1))
    {s : ℝ} (hs : s ≠ 0) : LaunchAgreement f g A s := by
  let b := minusOneCut n
  let S := cayleyAt b.val A
  obtain ⟨hAb, hSs, hSc⟩ := cayley_unipotent_has_scalings hA hN
  let T (r t : ℝ) := transportSymmetric t (r • S)
  have hc : Continuous (fun z : ℝ × ℝ => T z.1 z.2) := transportSymmetric_scaled_continuous S
  have hT0 (t : ℝ) : T 0 t = 0 := by simp only [T, zero_smul, transportSymmetric_at_zero_matrix]
  have he1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, (T r t - canonicalJ (n + n)).det ≠ 0 :=
    eventually_transportSymmetric_cut S
  have hTs : Tendsto (fun r => (-2 : ℝ) • T r 1) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun r => (-2 : ℝ) • T r 1) :=
      (hc.comp (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))).const_smul (-2 : ℝ)
    simpa only [hT0, smul_zero] using h.continuousAt (x := (0 : ℝ)).tendsto
  have hnb : 1 ≤ n + n := by omega
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ B : Matrix (Fin (n+n)) (Fin (n+n)) ℝ,
      B.transpose = B → (-2 : ℝ) • T r 1 = shearModel B → LaunchAgreement f g (expModel ((-2 : ℝ) • T r 1)) s :=
    hTs.eventually (eventually_launchAgreement_small_shear hf hg hnb hs)
  have hright : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨ε, hε, hεd, hεs⟩ := (hright.and ((he1.and hsmall).filter_mono nhdsWithin_le_nhds)).exists
  let P (t : ℝ) := (1 - t + t * ε) • S
  have hP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t + t * ε := by
    by_cases h : t = 0
    · simp [h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) hε)
  have hPc : ContinuousOn P (Icc (0 : ℝ) 1) := by
    apply Continuous.continuousOn
    unfold P
    fun_prop
  have hs₀ : IsSymplectic (uncayleyAt b.val (ε • S)) :=
    (uncayleyAt_symplectic b.2.1 (by rw [Matrix.transpose_smul, hSs]) (hSc ε)).1
  have hP0 : P 0 = S := by norm_num [P]
  have hPφ := launch_agreement_of_cayley_curve hf.1 hg.1 hn b P hPc
    (fun t _ => by dsimp only [P]; rw [Matrix.transpose_smul, hSs]) (fun t _ => hSc _) (by
      intro t ht
      change Module.finrank ℝ (P t - cayleyAt b.val 1).toQuadraticForm'.radical = _
      rw [show cayleyAt b.val 1 = 0 from cayleyAt_minus_one_one n, sub_zero, sub_zero, hP0]
      dsimp only [P]
      exact matrixQuadratic_radical_smul_finrank hSs (hP t ht).ne') hs
  have hPa : uncayleyAt b.val (P 0) = A := by
    rw [hP0]
    exact uncayleyAt_cayleyAt b.2.1 hAb
  rw [hPa, show P 1 = ε • S by simp [P]] at hPφ
  apply hPφ.mpr
  apply (launchAgreement_product_iff hf hg hn hn hs₀ (by simp [IsSymplectic]) (launchAgreement_one hf hg hn hs)).mp
  let ψ (t : ℝ) := T ε t
  let b' := minusOneCut (n+n)
  have hψ : ContinuousOn ψ (Icc (0 : ℝ) 1) := (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hψS (t : ℝ) : (ψ t).transpose = ψ t := transportSymmetric_transpose _ (by rw [Matrix.transpose_smul, hSs])
  have hφ := launch_agreement_of_cayley_curve hf.1 hg.1 hnb b' ψ hψ (fun t _ => hψS t) hεd (by
    intro t _
    rw [show cayleyAt b'.val 1 = 0 from cayleyAt_minus_one_one _, sub_zero, sub_zero]
    exact nullity_transportSymmetric (by rw [Matrix.transpose_smul, hSs]) t) hs
  have hψ₀ : uncayleyAt b'.val (ψ 0) = symplecticSum (uncayleyAt b.val (ε • S)) 1 := by
    change uncayleyAt b'.val (transportSymmetric 0 (ε • S)) = _
    rw [transportSymmetric_zero]
    exact uncayleyAt_stabilization (by rw [Matrix.transpose_smul, hSs]) (hSc ε)
  rw [hψ₀] at hφ
  apply hφ.mpr
  obtain ⟨B, hB, hψ₁⟩ := transportSymmetric_one (S := ε • S) (by rw [Matrix.transpose_smul, hSs])
  change ψ 1 = shearModel B at hψ₁
  have hscale (c : ℝ) : c • T ε 1 = shearModel (c • B) := by
    rw [show T ε 1 = shearModel B from hψ₁]
    simp only [shearModel, Matrix.fromBlocks_smul, smul_zero]
  have hLaunch := hεs ((-2 : ℝ) • B) (by rw [Matrix.transpose_smul, hB]) (hscale (-2))
  have hEnd : uncayleyAt b'.val (ψ 1) = expModel ((-2 : ℝ) • T ε 1) := by
    change uncayleyAt (minusOneCut (n + n)).val (T ε 1) = _
    rw [show T ε 1 = shearModel B from hψ₁]
    exact uncayleyAt_shearModel B
  rw [hEnd]
  exact hLaunch

end LaunchNormalization

private theorem launchAgreement_all {f g : RsFamily} (hf : RsSixAxioms f) (hg : RsSixAxioms g)
    {n : ℕ} (hn : 1 ≤ n) {A : GroupedRealMatrix n} (hA : IsSymplectic A) {s : ℝ} (hs : s ≠ 0) :
    LaunchAgreement f g A s := by
  obtain ⟨m, k, he, P, Q, T, hT, hP, hQ, hPN, hQN, hconj⟩ := exists_fitting_symplectic_conjugacy hA
  subst n
  change A = T * symplecticSum P Q * T⁻¹ at hconj
  let X : SymplecticSpace (m + k) := ⟨symplecticSum P Q, symplecticSum_isSymplectic hP hQ⟩
  have hX : LaunchAgreement f g X.val s := by
    by_cases hm : 1 ≤ m
    · by_cases hk : 1 ≤ k
      · exact (launchAgreement_product_iff hf hg hm hk hP hQ
          (launchAgreement_nonfixed hf.1 hg.1 hk hQ hQN s)).mpr (launchAgreement_unipotent hf hg hm hP hPN hs)
      · have hk0 : k = 0 := by omega
        subst k
        apply launchAgreement_unipotent hf hg hn X.property _ hs
        have hQS : Q - 1 = (0 : GroupedRealMatrix 0) := Subsingleton.elim _ _
        obtain ⟨i, hi⟩ := hPN
        have hi' : ((P - 1, Q - 1) : GroupedRealMatrix m × GroupedRealMatrix 0) ^ i = 0 :=
          Prod.ext hi (Subsingleton.elim _ _)
        have hN : IsNilpotent ((P - 1, Q - 1) : GroupedRealMatrix m × GroupedRealMatrix 0) := ⟨i, hi'⟩
        change IsNilpotent (symplecticSum P Q - 1)
        rw [← symplecticSumHom_apply, ← map_one (symplecticSumHom m 0), symplecticSumHom_sub]
        exact hN.map _
    · have hm0 : m = 0 := by omega
      subst m
      apply launchAgreement_nonfixed hf.1 hg.1 hn X.property _ s
      change (symplecticSum P Q - 1).det ≠ 0
      rw [← symplecticSumHom_apply, ← map_one (symplecticSumHom 0 k), symplecticSumHom_sub, symplecticSumHom_det]
      exact mul_ne_zero (by simp) hQN
  let One : SymplecticSpace (m + k) := ⟨1, by simp [IsSymplectic]⟩
  let K : SymplecticSpace (m + k) := ⟨T, hT⟩
  letI : PathConnectedSpace (SymplecticSpace (m + k)) := symplectic_pathConnected hn
  let p := ((PathConnectedSpace.somePath One K).prod (Path.refl X)).map conjMap.continuous
  have h0 : (conjMap (One, X)).val = X.val := by simp [One]
  have h1 : (conjMap (K, X)).val = A := by simpa [K, X] using hconj.symm
  have h := launch_agreement_of_constant_nullity hf.1 hg.1 hn p
    (fun t => conjugate_crossingSpace_finrank ((PathConnectedSpace.somePath One K) t) X) hs
  change LaunchAgreement f g (conjMap (One, X)).val s ↔ LaunchAgreement f g (conjMap (K, X)).val s at h
  exact h1 ▸ h.mp (h0.symm ▸ hX)

private theorem rsSixAxioms_unique {f g : RsFamily} (hf : RsSixAxioms f) (hg : RsSixAxioms g)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ → GroupedRealMatrix n} (hp : IsPath p 1) : f n p = g n p := by
  obtain ⟨q, hq, hhom, D, hD, hJ⟩ := exists_definite_regular_representative hp
  have hagree := agreement_on_definite_jet_path hf.1 hg.1 hn
    (fun A s hs => launchAgreement_all hf hg hn A.property hs) hq.1 hD hJ
  exact (hf.1.2.1 n hn _ _ hp hq.1 hhom).trans (hagree.trans (hg.1.2.1 n hn _ _ hp hq.1 hhom).symm)

end QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Gap50repair.P01 in
/-- Existence and uniqueness for the six graph Robbin–Salamon axioms. -/
theorem solution :
    RsSixAxioms (fun _ p => robbinSalamon p) ∧
    (∀ f, RsSixAxioms f → ∀ n, 1 ≤ n → ∀ p, IsPath p 1 → f n p = robbinSalamon p) := by
  refine ⟨robbinSalamon_satisfies_six, ?_⟩
  intro f hf n hn p hp
  exact rsSixAxioms_unique hf robbinSalamon_satisfies_six hn hp
