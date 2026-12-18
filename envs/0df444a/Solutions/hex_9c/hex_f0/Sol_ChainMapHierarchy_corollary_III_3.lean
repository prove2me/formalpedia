-- Prove2me | solution 1 for ChainMapHierarchy.corollary_III_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:00:54.757034+00:00
-- url     : https://prove2.me/submissions/b6414b2f-6051-4696-8a43-c73d33d8d5ac

import Mathlib
import Definitions.hex_49.hex_96.Def_ChainMapHierarchy_CSSCode

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CM3

variable {C : F2Complex}

def permOp {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) : Op Q :=
  Matrix.of fun y' y => if y' = f y then 1 else 0

lemma permOp_mulVec {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) (hf : ∀ y, f (f y) = y)
    (ψ : State Q) (y' : Cfg Q) : (permOp f *ᵥ ψ) y' = ψ (f y') := by
  simp only [permOp, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y')]
  · rw [hf, if_pos rfl, one_mul]
  · intro y _ hy
    have : ¬ y' = f y := by
      intro h
      apply hy
      rw [h, hf]
    rw [if_neg this, zero_mul]
  · simp

lemma cfg_add_self {Q : Type} (a : Q → ZMod 2) : a + a = 0 := by
  funext q
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  simp [this]

lemma xOp_mulVec {Q : Type} [Fintype Q] (a : Q → ZMod 2) (ψ : State Q) (y : Cfg Q) :
    (xOp a *ᵥ ψ) y = ψ (y + a) := by
  have h : xOp a = permOp (fun t => t + a) := by
    ext s t
    simp [xOp, permOp]
  rw [h, permOp_mulVec _ (fun t => by
    show t + a + a = t
    rw [add_assoc, cfg_add_self, add_zero])]

lemma zOp_mulVec {Q : Type} [Fintype Q] (b : Q → ZMod 2) (ψ : State Q) (y : Cfg Q) :
    (zOp b *ᵥ ψ) y = sgn2 (dot b y) * ψ y := by
  simp [zOp, Matrix.mulVec_diagonal]

lemma mem_codeSpaceOf {Q : Type} [Fintype Q] (Zc Xc : Set (Q → ZMod 2)) (ψ : State Q) :
    ψ ∈ codeSpaceOf Zc Xc ↔ (∀ z ∈ Zc, zOp z *ᵥ ψ = ψ) ∧ (∀ x ∈ Xc, xOp x *ᵥ ψ = ψ) := by
  simp [codeSpaceOf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma sgn2_eq_one {t : ZMod 2} (h : sgn2 t = 1) : t = 0 := by
  by_contra ht
  simp only [sgn2, if_neg ht] at h
  norm_num at h

lemma cobd_basisVec (x p : C.ι) : C.cobdMap (C.basisVec x) p = C.bd x p := by
  simp [cobdMap, basisVec, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

lemma cobd_cobd (hC : C.IsChainComplex) (β : C.ι → ZMod 2) : C.cobdMap (C.cobdMap β) = 0 := by
  have h : C.bdᵀ * C.bdᵀ = 0 := by
    rw [← Matrix.transpose_mul, hC.2, Matrix.transpose_zero]
  simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]


lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma dot_add_right {Q : Type} [Fintype Q] (b s t : Q → ZMod 2) :
    dot b (s + t) = dot b s + dot b t := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma sgn2_add_one (t : ZMod 2) : sgn2 (t + 1) = - sgn2 t := by
  rcases zmod2_cases t with rfl | rfl
  · simp [sgn2]
  · have : (1 : ZMod 2) + 1 = 0 := by decide
    simp [sgn2, this]

/-- Sums over all basis elements, restricted to degree `0`. -/
lemma sum_deg0 (f : C.ι → ZMod 2) (hf : ∀ x, C.deg x ≠ 0 → f x = 0) :
    ∑ x, f x = ∑ q : C.Qubit, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => C.deg x = 0))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => C.deg x = 0) (Finset.univ.filter fun x => C.deg x = 0)
    (by simp) f]

lemma ofQ_apply_q (u : C.Qubit → ZMod 2) (q : C.Qubit) : C.ofQ u q.1 = u q := by
  simp [ofQ, q.2]

lemma ofQ_ne (u : C.Qubit → ZMod 2) (x : C.ι) (hx : C.deg x ≠ 0) : C.ofQ u x = 0 := by
  simp [ofQ, hx]

lemma ofQ_add (u v : C.Qubit → ZMod 2) : C.ofQ (u + v) = C.ofQ u + C.ofQ v := by
  funext x
  by_cases hx : C.deg x = 0 <;> simp [ofQ, hx]

lemma ofQ_toQ (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule 0) : C.ofQ (C.toQ a) = a := by
  funext x
  by_cases hx : C.deg x = 0
  · simp [ofQ, toQ, hx]
  · simp only [ofQ, dif_neg hx]
    exact (ha x hx).symm

lemma toQ_ofQ (u : C.Qubit → ZMod 2) : C.toQ (C.ofQ u) = u := by
  funext q
  exact ofQ_apply_q u q

lemma toQ_add (a b : C.ι → ZMod 2) : C.toQ (a + b) = C.toQ a + C.toQ b := rfl

lemma ofQ_mem_deg (u : C.Qubit → ZMod 2) : C.ofQ u ∈ C.degSubmodule 0 := by
  intro x hx
  exact ofQ_ne u x hx

/-- The `Z`-check at `p` evaluates the coboundary of the configuration. -/
lemma dot_zcheck (p : C.ι) (y : C.Qubit → ZMod 2) :
    dot (C.toQ (C.bdMap (C.basisVec p))) y = C.cobdMap (C.ofQ y) p := by
  have h1 : C.cobdMap (C.ofQ y) p = ∑ x, C.ofQ y x * C.bd x p := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h1, sum_deg0 _ (fun x hx => by rw [ofQ_ne y x hx, zero_mul])]
  simp only [dot, toQ, bdMap, basisVec, Matrix.mulVecLin_apply, ofQ_apply_q]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Matrix.mulVec_single_one, Matrix.col_apply, mul_comm]

/-- The coboundary of a `0`-cochain vanishes off degree `1`. -/
lemma cobd_deg0_off (hC : C.IsChainComplex) (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule 0)
    (p : C.ι) (hp : C.deg p ≠ 1) : C.cobdMap a p = 0 := by
  simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hx : C.deg x = 0
  · have : C.bd x p = 0 := by
      by_contra h
      have := hC.1 x p h
      omega
    rw [this, zero_mul]
  · rw [ha x hx, mul_zero]

lemma mem_cocycles_iff (hC : C.IsChainComplex) (y : C.Qubit → ZMod 2) :
    C.ofQ y ∈ C.cocycles 0 ↔ ∀ p, C.deg p = 1 → C.cobdMap (C.ofQ y) p = 0 := by
  constructor
  · intro h p _
    have := (Submodule.mem_inf.mp h).2
    rw [LinearMap.mem_ker] at this
    rw [this]
    rfl
  · intro h
    refine Submodule.mem_inf.mpr ⟨ofQ_mem_deg y, ?_⟩
    rw [LinearMap.mem_ker]
    funext p
    by_cases hp : C.deg p = 1
    · exact h p hp
    · exact cobd_deg0_off hC _ (ofQ_mem_deg y) p hp

/-- The `X`-checks are `0`-cochains. -/
lemma cobd_basis_deg (hC : C.IsChainComplex) (v : C.ι) (hv : C.deg v = -1) :
    C.cobdMap (C.basisVec v) ∈ C.degSubmodule 0 := by
  intro x hx
  rw [cobd_basisVec]
  by_contra h
  have := hC.1 v x h
  omega

/-- Characterization of the code space. -/
lemma mem_code_iff (hC : C.IsChainComplex) (ψ : State C.Qubit) :
    ψ ∈ C.codeSpace ↔ (∀ y, ψ y ≠ 0 → C.ofQ y ∈ C.cocycles 0) ∧
      (∀ v, C.deg v = -1 → ∀ y, ψ (y + C.toQ (C.cobdMap (C.basisVec v))) = ψ y) := by
  rw [codeSpace, mem_codeSpaceOf]
  constructor
  · rintro ⟨hZ, hX⟩
    refine ⟨fun y hy => ?_, fun v hv y => ?_⟩
    · rw [mem_cocycles_iff hC]
      intro p hp
      have h1 := congrFun (hZ _ ⟨p, hp, rfl⟩) y
      rw [zOp_mulVec, dot_zcheck] at h1
      have h2 : sgn2 (C.cobdMap (C.ofQ y) p) = 1 := by
        have := mul_right_cancel₀ hy (h1.trans (one_mul _).symm)
        exact this
      exact sgn2_eq_one h2
    · have h1 := congrFun (hX _ ⟨v, hv, rfl⟩) y
      rw [xOp_mulVec] at h1
      exact h1
  · rintro ⟨hZ, hX⟩
    refine ⟨fun z hz => ?_, fun x hx => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hz
      funext y
      rw [zOp_mulVec, dot_zcheck]
      by_cases hy : ψ y = 0
      · rw [hy, mul_zero]
      · have h1 := (mem_cocycles_iff hC y).mp (hZ y hy) p hp
        rw [h1]
        simp [sgn2]
    · obtain ⟨v, hv, rfl⟩ := hx
      funext y
      rw [xOp_mulVec]
      exact hX v hv y


/-! ### Logical Paulis -/

lemma xOp_mulVec' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (a : Q → ZMod 2)
    (ψ : State Q) (y : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (xOp a) ψ y = ψ (y + a) := by
  simp only [Matrix.mulVec, dotProduct, xOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + a)]
  · have : y = y + a + a := by rw [add_assoc, cfg_add_self, add_zero]
    rw [if_pos this, one_mul]
  · intro t _ ht
    have : ¬ y = t + a := by
      intro h
      apply ht
      rw [h, add_assoc, cfg_add_self, add_zero]
    rw [if_neg this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma zOp_mulVec' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (b : Q → ZMod 2)
    (ψ : State Q) (y : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (zOp b) ψ y = sgn2 (dot b y) * ψ y := by
  simp only [Matrix.mulVec, dotProduct, zOp, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl]
  · intro t _ ht
    rw [if_neg (Ne.symm ht), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma dot_comm' {Q : Type} [Fintype Q] (b s : Q → ZMod 2) : dot b s = dot s b := by
  simp only [dot, mul_comm]

lemma dot_cycle_xcheck (b : C.ι → ZMod 2) (hb : b ∈ C.cycles 0) (v : C.ι) :
    dot (C.toQ b) (C.toQ (C.cobdMap (C.basisVec v))) = 0 := by
  have hb0 := (Submodule.mem_inf.mp hb).1
  have hb1 : C.bdMap b = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hb).2
  have h : C.bdMap b v = ∑ x, C.bd v x * b x := by
    simp [bdMap, Matrix.mulVec, dotProduct]
  rw [hb1, Pi.zero_apply, sum_deg0 _ (fun x hx => by rw [hb0 x hx, mul_zero])] at h
  simp only [dot, toQ, cobd_basisVec]
  rw [h]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  ring

lemma part1 (hC : C.IsChainComplex) (b : C.ι → ZMod 2) (hb : b ∈ C.cycles 0) :
    Preserves (zOp (C.toQ b)) C.codeSpace := by
  intro ψ hψ
  rw [mem_code_iff hC] at hψ ⊢
  obtain ⟨hZ, hX⟩ := hψ
  refine ⟨fun y hy => hZ y (fun h => hy (by rw [zOp_mulVec, h, mul_zero])), fun v hv y => ?_⟩
  rw [zOp_mulVec, zOp_mulVec, hX v hv y, dot_add_right, dot_cycle_xcheck b hb v, add_zero]

lemma part2 (hC : C.IsChainComplex) (a : C.ι → ZMod 2) (ha : a ∈ C.cocycles 0) :
    Preserves (xOp (C.toQ a)) C.codeSpace := by
  intro ψ hψ
  rw [mem_code_iff hC] at hψ ⊢
  obtain ⟨hZ, hX⟩ := hψ
  refine ⟨fun y hy => ?_, fun v hv y => ?_⟩
  · rw [xOp_mulVec] at hy
    have h1 := hZ _ hy
    rw [ofQ_add, ofQ_toQ a (Submodule.mem_inf.mp ha).1] at h1
    have h2 := Submodule.sub_mem _ h1 ha
    simpa using h2
  · rw [xOp_mulVec, xOp_mulVec]
    rw [show y + C.toQ (C.cobdMap (C.basisVec v)) + C.toQ a =
      (y + C.toQ a) + C.toQ (C.cobdMap (C.basisVec v)) by abel]
    exact hX v hv _

/-- The code state `|0̄⟩`: the indicator of the coboundaries. -/
def psi0 (C : F2Complex) : State C.Qubit := fun y => if C.ofQ y ∈ C.coboundaries 0 then 1 else 0

lemma cob_le_coc (hC : C.IsChainComplex) : C.coboundaries 0 ≤ C.cocycles 0 := by
  intro c hc
  obtain ⟨hc0, hc1⟩ := Submodule.mem_inf.mp hc
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hc1
  exact Submodule.mem_inf.mpr ⟨hc0, LinearMap.mem_ker.mpr (cobd_cobd hC w)⟩

lemma ofQ_zero : C.ofQ 0 = 0 := by
  funext x
  simp [ofQ]

lemma psi0_zero : psi0 C 0 = 1 := by
  simp only [psi0, ofQ_zero, if_pos (Submodule.zero_mem _)]

lemma xcheck_mem_cob (hC : C.IsChainComplex) (v : C.ι) (hv : C.deg v = -1) :
    C.cobdMap (C.basisVec v) ∈ C.coboundaries 0 :=
  Submodule.mem_inf.mpr ⟨cobd_basis_deg hC v hv, LinearMap.mem_range_self _ _⟩

lemma psi0_mem (hC : C.IsChainComplex) : psi0 C ∈ C.codeSpace := by
  rw [mem_code_iff hC]
  refine ⟨fun y hy => ?_, fun v hv y => ?_⟩
  · unfold psi0 at hy
    split_ifs at hy with h
    · exact cob_le_coc hC h
    · exact absurd rfl hy
  · unfold psi0
    rw [ofQ_add, ofQ_toQ _ (cobd_basis_deg hC v hv)]
    have hmem := xcheck_mem_cob hC v hv
    by_cases h : C.ofQ y ∈ C.coboundaries 0
    · rw [if_pos (Submodule.add_mem _ h hmem), if_pos h]
    · rw [if_neg (fun h' => h (by simpa using Submodule.sub_mem _ h' hmem)), if_neg h]

lemma part4 (hC : C.IsChainComplex) (a : C.ι → ZMod 2) (ha : a ∈ C.cocycles 0)
    (hna : a ∉ C.coboundaries 0) :
    ¬ ∃ c : ℂ, ∀ ψ ∈ C.codeSpace, xOp (C.toQ a) *ᵥ ψ = c • ψ := by
  rintro ⟨c, hc⟩
  have h := congrFun (hc _ (psi0_mem hC)) (C.toQ a)
  rw [xOp_mulVec', cfg_add_self, psi0_zero, Pi.smul_apply, smul_eq_mul] at h
  have h2 : psi0 C (C.toQ a) = 0 := by
    simp only [psi0]
    rw [ofQ_toQ a (Submodule.mem_inf.mp ha).1, if_neg hna]
  rw [h2, mul_zero] at h
  exact one_ne_zero h

lemma exists_dual (hC : C.IsChainComplex) (b : C.ι → ZMod 2) (hb : b ∈ C.cycles 0)
    (hnb : b ∉ C.boundaries 0) : ∃ a, a ∈ C.cocycles 0 ∧ dot (C.toQ a) (C.toQ b) = 1 := by
  obtain ⟨f, hfb, hf⟩ := Submodule.exists_le_ker_of_notMem hnb
  set a : C.ι → ZMod 2 := fun x => if C.deg x = 0 then f (C.basisVec x) else 0 with hadef
  have ha0 : a ∈ C.degSubmodule 0 := fun x hx => by simp [a, hx]
  have hb0 := (Submodule.mem_inf.mp hb).1
  have hbexp : b = ∑ q : C.Qubit, b q.1 • C.basisVec q.1 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    by_cases hx : C.deg x = 0
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro q _ hq
        rw [Pi.single_eq_of_ne (fun h => hq (Subtype.ext h.symm)), mul_zero]
      · simp
    · rw [hb0 x hx]
      symm
      refine Finset.sum_eq_zero (fun q _ => ?_)
      rw [Pi.single_eq_of_ne (fun (h : x = q.1) => hx (h ▸ q.2)), mul_zero]
  have hpair : dot (C.toQ a) (C.toQ b) = f b := by
    conv_rhs => rw [hbexp]
    rw [map_sum]
    simp only [dot, toQ, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [a, if_pos q.2]
    ring
  refine ⟨a, Submodule.mem_inf.mpr ⟨ha0, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
  · funext p
    by_cases hp : C.deg p = 1
    · have hbd : C.bdMap (C.basisVec p) = ∑ q : C.Qubit, C.bd q.1 p • C.basisVec q.1 := by
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bdMap, basisVec,
          Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
        by_cases hx : C.deg x = 0
        · rw [Finset.sum_eq_single ⟨x, hx⟩]
          · simp
          · intro q _ hq
            rw [Pi.single_eq_of_ne (fun h => hq (Subtype.ext h.symm)), mul_zero]
          · simp
        · have : C.bd x p = 0 := by
            by_contra h
            have := hC.1 x p h
            omega
          rw [this]
          symm
          refine Finset.sum_eq_zero (fun q _ => ?_)
          rw [Pi.single_eq_of_ne (fun (h : x = q.1) => hx (h ▸ q.2)), mul_zero]
      have hmem : C.bdMap (C.basisVec p) ∈ C.boundaries 0 := by
        refine Submodule.mem_inf.mpr ⟨fun x hx => ?_, LinearMap.mem_range_self _ _⟩
        simp only [bdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
          Matrix.col_apply]
        by_contra h
        have := hC.1 x p h
        omega
      have h1 : C.cobdMap a p = f (C.bdMap (C.basisVec p)) := by
        rw [hbd, map_sum]
        have : C.cobdMap a p = ∑ x, a x * C.bd x p := by
          simp [cobdMap, Matrix.vecMul, dotProduct]
        rw [this, sum_deg0 _ (fun x hx => by rw [ha0 x hx, zero_mul])]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        simp only [map_smul, smul_eq_mul, a, if_pos q.2]
        ring
      rw [h1]
      exact hf hmem
    · exact cobd_deg0_off hC a ha0 p hp
  · rw [hpair]
    rcases zmod2_cases (f b) with h | h
    · exact absurd h hfb
    · exact h

lemma part3 (hC : C.IsChainComplex) (b : C.ι → ZMod 2) (hb : b ∈ C.cycles 0)
    (hnb : b ∉ C.boundaries 0) :
    ¬ ∃ c : ℂ, ∀ ψ ∈ C.codeSpace, zOp (C.toQ b) *ᵥ ψ = c • ψ := by
  rintro ⟨c, hc⟩
  obtain ⟨a, ha, hab⟩ := exists_dual hC b hb hnb
  have h0 := congrFun (hc _ (psi0_mem hC)) 0
  rw [zOp_mulVec', Pi.smul_apply, smul_eq_mul, psi0_zero] at h0
  have hdot0 : dot (C.toQ b) (0 : C.Qubit → ZMod 2) = 0 := by simp [dot]
  rw [hdot0] at h0
  have hc1 : c = 1 := by
    simp only [sgn2, if_pos rfl, mul_one] at h0
    exact h0.symm
  have h1 := congrFun (hc _ (part2 hC a ha _ (psi0_mem hC))) (C.toQ a)
  rw [zOp_mulVec', Pi.smul_apply, smul_eq_mul, xOp_mulVec', cfg_add_self, psi0_zero,
    dot_comm', hab, hc1] at h1
  have : sgn2 1 = -1 := by simp [sgn2]
  rw [this] at h1
  norm_num at h1


/-! ### `dim H_0 = dim H^0` -/

lemma sum_degj (j : ℤ) (f : C.ι → ZMod 2) (hf : ∀ x, C.deg x ≠ j → f x = 0) :
    ∑ x, f x = ∑ q : {x : C.ι // C.deg x = j}, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => C.deg x = j))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => C.deg x = j) (Finset.univ.filter fun x => C.deg x = j)
    (by simp) f]

/-- Extension by zero from the degree-`j` basis elements. -/
def ext0 (C : F2Complex) (j : ℤ) : ({x : C.ι // C.deg x = j} → ZMod 2) →ₗ[ZMod 2] (C.ι → ZMod 2) where
  toFun u x := if h : C.deg x = j then u ⟨x, h⟩ else 0
  map_add' u v := by
    funext x
    by_cases h : C.deg x = j <;> simp [h]
  map_smul' c u := by
    funext x
    by_cases h : C.deg x = j <;> simp [h]

lemma ext0_apply_q (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (q : {x : C.ι // C.deg x = j}) :
    ext0 C j u q.1 = u q := by
  simp [ext0, q.2]

lemma ext0_ne (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (x : C.ι) (hx : C.deg x ≠ j) :
    ext0 C j u x = 0 := by
  simp [ext0, hx]

lemma ext0_inj (j : ℤ) : Function.Injective (ext0 C j) := by
  intro u v h
  funext q
  rw [← ext0_apply_q j u q, ← ext0_apply_q j v q, h]

lemma ext0_toQ (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule 0) :
    ext0 C 0 (fun q => a q.1) = a := by
  funext x
  by_cases hx : C.deg x = 0
  · simp [ext0, hx]
  · simp only [ext0, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hx]
    exact (ha x hx).symm

lemma ext0_mem (u : {x : C.ι // C.deg x = 0} → ZMod 2) : ext0 C 0 u ∈ C.degSubmodule 0 :=
  fun x hx => ext0_ne 0 u x hx

/-- The block `∂_0 : C_0 → C_{-1}`. -/
def A0 (C : F2Complex) : Matrix {x : C.ι // C.deg x = -1} {x : C.ι // C.deg x = 0} (ZMod 2) :=
  fun v q => C.bd v.1 q.1

/-- The block `∂_1 : C_1 → C_0`. -/
def A1 (C : F2Complex) : Matrix {x : C.ι // C.deg x = 0} {x : C.ι // C.deg x = 1} (ZMod 2) :=
  fun q p => C.bd q.1 p.1

lemma bd_ext0 (hC : C.IsChainComplex) (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (z : C.ι) :
    C.bdMap (ext0 C j u) z = if h : C.deg z + 1 = j then
      ∑ q : {x : C.ι // C.deg x = j}, C.bd z q.1 * u q else 0 := by
  have h1 : C.bdMap (ext0 C j u) z = ∑ x, C.bd z x * ext0 C j u x := by
    simp [bdMap, Matrix.mulVec, dotProduct]
  rw [h1, sum_degj j _ (fun x hx => by rw [ext0_ne j u x hx, mul_zero])]
  simp only [ext0_apply_q]
  split_ifs with h
  · rfl
  · refine Finset.sum_eq_zero (fun q _ => ?_)
    have : C.bd z q.1 = 0 := by
      by_contra hne
      have := hC.1 z q.1 hne
      exact h (this.trans q.2)
    rw [this, zero_mul]

lemma cobd_ext0 (hC : C.IsChainComplex) (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (z : C.ι) :
    C.cobdMap (ext0 C j u) z = if h : j + 1 = C.deg z then
      ∑ q : {x : C.ι // C.deg x = j}, C.bd q.1 z * u q else 0 := by
  have h1 : C.cobdMap (ext0 C j u) z = ∑ x, ext0 C j u x * C.bd x z := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h1, sum_degj j _ (fun x hx => by rw [ext0_ne j u x hx, zero_mul])]
  simp only [ext0_apply_q]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  · refine Finset.sum_eq_zero (fun q _ => ?_)
    have : C.bd q.1 z = 0 := by
      by_contra hne
      have := hC.1 q.1 z hne
      rw [q.2] at this
      exact h this
    rw [this, mul_zero]

lemma cycles_eq (hC : C.IsChainComplex) :
    C.cycles 0 = (LinearMap.ker (Matrix.mulVecLin (A0 C))).map (ext0 C 0) := by
  ext b
  constructor
  · intro hb
    have hb0 := (Submodule.mem_inf.mp hb).1
    have hb1 : C.bdMap b = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hb).2
    refine ⟨fun q => b q.1, ?_, ext0_toQ b hb0⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext v
    have h := congrFun hb1 v.1
    rw [← ext0_toQ b hb0, bd_ext0 hC 0 _ v.1, dif_pos (by rw [v.2]; norm_num)] at h
    simpa [A0, Matrix.mulVec, dotProduct] using h
  · rintro ⟨u, hu, rfl⟩
    refine Submodule.mem_inf.mpr ⟨ext0_mem u, LinearMap.mem_ker.mpr ?_⟩
    funext z
    rw [bd_ext0 hC 0 u z]
    split_ifs with h
    · have hz : C.deg z = -1 := by omega
      have := congrFun (LinearMap.mem_ker.mp hu) ⟨z, hz⟩
      simpa [A0, Matrix.mulVec, dotProduct] using this
    · rfl

lemma cocycles_eq (hC : C.IsChainComplex) :
    C.cocycles 0 = (LinearMap.ker (Matrix.mulVecLin (A1 C)ᵀ)).map (ext0 C 0) := by
  ext a
  constructor
  · intro ha
    have ha0 := (Submodule.mem_inf.mp ha).1
    have ha1 : C.cobdMap a = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp ha).2
    refine ⟨fun q => a q.1, ?_, ext0_toQ a ha0⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext p
    have h := congrFun ha1 p.1
    rw [← ext0_toQ a ha0, cobd_ext0 hC 0 _ p.1, dif_pos (by rw [p.2]; norm_num)] at h
    simp only [A1, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply]
    exact h
  · rintro ⟨u, hu, rfl⟩
    refine Submodule.mem_inf.mpr ⟨ext0_mem u, LinearMap.mem_ker.mpr ?_⟩
    funext z
    rw [cobd_ext0 hC 0 u z]
    split_ifs with h
    · have hz : C.deg z = 1 := by omega
      have := congrFun (LinearMap.mem_ker.mp hu) ⟨z, hz⟩
      simp only [A1, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at this
      exact this
    · rfl

lemma boundaries_eq (hC : C.IsChainComplex) :
    C.boundaries 0 = (LinearMap.range (Matrix.mulVecLin (A1 C))).map (ext0 C 0) := by
  ext b
  constructor
  · intro hb
    have hb0 := (Submodule.mem_inf.mp hb).1
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hb).2
    refine ⟨fun q => b q.1, ⟨fun p => c p.1, ?_⟩, ext0_toQ b hb0⟩
    funext q
    have h := congrFun hc q.1
    have h1 : C.bdMap c q.1 = ∑ x, C.bd q.1 x * c x := by
      simp [bdMap, Matrix.mulVec, dotProduct]
    rw [h1, sum_degj 1 _ (fun x hx => by
      have : C.bd q.1 x = 0 := by
        by_contra hne
        have := hC.1 q.1 x hne
        rw [q.2] at this
        exact hx this.symm
      rw [this, zero_mul])] at h
    simpa [A1, Matrix.mulVec, dotProduct] using h
  · rintro ⟨u, ⟨w, rfl⟩, rfl⟩
    refine Submodule.mem_inf.mpr ⟨ext0_mem _, LinearMap.mem_range.mpr ⟨ext0 C 1 w, ?_⟩⟩
    funext z
    rw [bd_ext0 hC 1 w z]
    split_ifs with h
    · have hz : C.deg z = 0 := by omega
      rw [show z = (⟨z, hz⟩ : {x : C.ι // C.deg x = 0}).1 from rfl, ext0_apply_q]
      simp [A1, Matrix.mulVec, dotProduct]
    · have hz : C.deg z ≠ 0 := by omega
      rw [ext0_ne 0 _ z hz]

lemma coboundaries_eq (hC : C.IsChainComplex) :
    C.coboundaries 0 = (LinearMap.range (Matrix.mulVecLin (A0 C)ᵀ)).map (ext0 C 0) := by
  ext a
  constructor
  · intro ha
    have ha0 := (Submodule.mem_inf.mp ha).1
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp ha).2
    refine ⟨fun q => a q.1, ⟨fun v => w v.1, ?_⟩, ext0_toQ a ha0⟩
    funext q
    have h := congrFun hw q.1
    have h1 : C.cobdMap w q.1 = ∑ x, w x * C.bd x q.1 := by
      simp [cobdMap, Matrix.vecMul, dotProduct]
    rw [h1, sum_degj (-1) _ (fun x hx => by
      have : C.bd x q.1 = 0 := by
        by_contra hne
        have := hC.1 x q.1 hne
        rw [q.2] at this
        exact hx (by omega)
      rw [this, mul_zero])] at h
    rw [← h]
    simp only [A0, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  · rintro ⟨u, ⟨w, rfl⟩, rfl⟩
    refine Submodule.mem_inf.mpr ⟨ext0_mem _, LinearMap.mem_range.mpr ⟨ext0 C (-1) w, ?_⟩⟩
    funext z
    rw [cobd_ext0 hC (-1) w z]
    split_ifs with h
    · have hz : C.deg z = 0 := by omega
      rw [show z = (⟨z, hz⟩ : {x : C.ι // C.deg x = 0}).1 from rfl, ext0_apply_q]
      simp only [A0, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      try (refine Finset.sum_congr rfl (fun v _ => ?_); ring)
    · have hz : C.deg z ≠ 0 := by omega
      rw [ext0_ne 0 _ z hz]


lemma finrank_map_ext0 (N : Submodule (ZMod 2) ({x : C.ι // C.deg x = 0} → ZMod 2)) :
    Module.finrank (ZMod 2) (N.map (ext0 C 0)) = Module.finrank (ZMod 2) N :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (ext0_inj 0) N)).symm

lemma bnd_le_cyc (hC : C.IsChainComplex) : C.boundaries 0 ≤ C.cycles 0 := by
  intro b hb
  obtain ⟨hb0, hb1⟩ := Submodule.mem_inf.mp hb
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hb1
  refine Submodule.mem_inf.mpr ⟨hb0, LinearMap.mem_ker.mpr ?_⟩
  show C.bd *ᵥ (C.bd *ᵥ c) = 0
  rw [Matrix.mulVec_mulVec, hC.2, Matrix.zero_mulVec]

lemma finrank_homology (hC : C.IsChainComplex) :
    Module.finrank (ZMod 2) (C.homology 0) =
      Module.finrank (ZMod 2) (C.cycles 0) - Module.finrank (ZMod 2) (C.boundaries 0) := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((C.boundaries 0).comap (C.cycles 0).subtype)
  have h2 : Module.finrank (ZMod 2) ((C.boundaries 0).comap (C.cycles 0).subtype) =
      Module.finrank (ZMod 2) (C.boundaries 0) :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (bnd_le_cyc hC))
  show Module.finrank (ZMod 2) ((C.cycles 0) ⧸ (C.boundaries 0).comap (C.cycles 0).subtype) = _
  omega

lemma finrank_cohomology (hC : C.IsChainComplex) :
    Module.finrank (ZMod 2) (C.cohomology 0) =
      Module.finrank (ZMod 2) (C.cocycles 0) - Module.finrank (ZMod 2) (C.coboundaries 0) := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((C.coboundaries 0).comap (C.cocycles 0).subtype)
  have h2 : Module.finrank (ZMod 2) ((C.coboundaries 0).comap (C.cocycles 0).subtype) =
      Module.finrank (ZMod 2) (C.coboundaries 0) :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (cob_le_coc hC))
  show Module.finrank (ZMod 2) ((C.cocycles 0) ⧸ (C.coboundaries 0).comap (C.cocycles 0).subtype) = _
  omega

lemma part6 (hC : C.IsChainComplex) :
    Module.finrank (ZMod 2) (C.homology 0) = Module.finrank (ZMod 2) (C.cohomology 0) := by
  rw [finrank_homology hC, finrank_cohomology hC, cycles_eq hC, boundaries_eq hC,
    cocycles_eq hC, coboundaries_eq hC, finrank_map_ext0, finrank_map_ext0, finrank_map_ext0,
    finrank_map_ext0]
  have r0 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (A0 C))
  have r1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (A1 C)ᵀ)
  have t0 : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (A0 C)ᵀ)) =
      Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (A0 C))) := by
    have := Matrix.rank_transpose (A0 C)
    unfold Matrix.rank at this
    exact this
  have t1 : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (A1 C)ᵀ)) =
      Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (A1 C))) := by
    have := Matrix.rank_transpose (A1 C)
    unfold Matrix.rank at this
    exact this
  omega


/-! ### The dimension of the code space -/

lemma toQ_ext0 (u : {x : C.ι // C.deg x = 0} → ZMod 2) : C.toQ (ext0 C 0 u) = u := by
  funext q
  exact ext0_apply_q 0 u q

/-- Code states are invariant under shifts by coboundaries. -/
lemma shift_cob (hC : C.IsChainComplex) (ψ : State C.Qubit) (hψ : ψ ∈ C.codeSpace)
    (c : C.ι → ZMod 2) (hc : c ∈ C.coboundaries 0) (y : C.Qubit → ZMod 2) :
    ψ (y + C.toQ c) = ψ y := by
  obtain ⟨_, hX⟩ := (mem_code_iff hC ψ).mp hψ
  rw [coboundaries_eq hC] at hc
  obtain ⟨u, ⟨w, rfl⟩, rfl⟩ := hc
  have hu : C.toQ (ext0 C 0 (Matrix.mulVecLin (A0 C)ᵀ w)) =
      ∑ v, w v • C.toQ (C.cobdMap (C.basisVec v.1)) := by
    rw [toQ_ext0]
    funext q
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, A0,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toQ, cobd_basisVec]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  rw [hu]
  revert y
  refine Finset.sum_induction _ (fun u => ∀ y, ψ (y + u) = ψ y) ?_ ?_ ?_
  · intro u₁ u₂ h1 h2 y
    rw [← add_assoc, h2, h1]
  · intro y
    rw [add_zero]
  · intro v _ y
    rcases zmod2_cases (w v) with h | h
    · rw [h, zero_smul, add_zero]
    · rw [h, one_smul]
      exact hX v.1 v.2 y

/-- A function on the cohomology gives a code state. -/
def ofFfun (f : C.cohomology 0 → ℂ) : State C.Qubit := fun y =>
  if hy : C.ofQ y ∈ C.cocycles 0 then f (Submodule.Quotient.mk ⟨C.ofQ y, hy⟩) else 0

lemma ofF_mem (hC : C.IsChainComplex) (f : C.cohomology 0 → ℂ) : ofFfun f ∈ C.codeSpace := by
  rw [mem_code_iff hC]
  refine ⟨fun y hy => ?_, fun v hv y => ?_⟩
  · by_contra h
    exact hy (by simp only [ofFfun, dif_neg h])
  · simp only [ofFfun]
    have hx := xcheck_mem_cob hC v hv
    have hx' := cob_le_coc hC hx
    have e : C.ofQ (y + C.toQ (C.cobdMap (C.basisVec v))) = C.ofQ y + C.cobdMap (C.basisVec v) := by
      rw [ofQ_add, ofQ_toQ _ (cobd_basis_deg hC v hv)]
    by_cases h : C.ofQ y ∈ C.cocycles 0
    · have h2 : C.ofQ (y + C.toQ (C.cobdMap (C.basisVec v))) ∈ C.cocycles 0 := by
        rw [e]; exact Submodule.add_mem _ h hx'
      rw [dif_pos h2, dif_pos h]
      congr 1
      rw [Submodule.Quotient.eq]
      show C.ofQ (y + C.toQ (C.cobdMap (C.basisVec v))) - C.ofQ y ∈ C.coboundaries 0
      rw [e, add_sub_cancel_left]
      exact hx
    · have h2 : C.ofQ (y + C.toQ (C.cobdMap (C.basisVec v))) ∉ C.cocycles 0 := by
        rw [e]
        intro h'
        exact h (by simpa using Submodule.sub_mem _ h' hx')
      rw [dif_neg h2, dif_neg h]

/-- Reading a code state on representatives of the cohomology classes. -/
def toF (C : F2Complex) : C.codeSpace →ₗ[ℂ] (C.cohomology 0 → ℂ) where
  toFun ψ h := ψ.1 (C.toQ (Quotient.out h).1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma out_spec (h : C.cohomology 0) :
    (Submodule.Quotient.mk (Quotient.out h) : C.cohomology 0) = h :=
  Quotient.out_eq h

def codeEquiv (hC : C.IsChainComplex) : C.codeSpace ≃ₗ[ℂ] (C.cohomology 0 → ℂ) :=
  { toF C with
    invFun := fun f => ⟨ofFfun f, ofF_mem hC f⟩
    left_inv := fun ψ => by
      apply Subtype.ext
      funext y
      show ofFfun (toF C ψ) y = ψ.1 y
      simp only [ofFfun]
      split_ifs with hy
      · show ψ.1 (C.toQ (Quotient.out
          (Submodule.Quotient.mk ⟨C.ofQ y, hy⟩ : C.cohomology 0)).1) = ψ.1 y
        set o := Quotient.out (Submodule.Quotient.mk ⟨C.ofQ y, hy⟩ : C.cohomology 0) with hodef
        have ho := out_spec (Submodule.Quotient.mk ⟨C.ofQ y, hy⟩ : C.cohomology 0)
        rw [← hodef, Submodule.Quotient.eq] at ho
        have hd : o.1 - C.ofQ y ∈ C.coboundaries 0 := ho
        have e : C.toQ o.1 = y + C.toQ (o.1 - C.ofQ y) := by
          funext q
          simp only [toQ, Pi.add_apply, Pi.sub_apply, ofQ_apply_q]
          ring
        rw [e, shift_cob hC ψ.1 ψ.2 _ hd y]
      · obtain ⟨hZ, _⟩ := (mem_code_iff hC ψ.1).mp ψ.2
        by_contra hne
        exact hy (hZ y (Ne.symm hne))
    right_inv := fun f => by
      funext h
      show ofFfun f (C.toQ (Quotient.out h).1) = f h
      simp only [ofFfun]
      have h0 := (Submodule.mem_inf.mp (Quotient.out h).2).1
      have hmem : C.ofQ (C.toQ (Quotient.out h).1) ∈ C.cocycles 0 := by
        rw [ofQ_toQ _ h0]
        exact (Quotient.out h).2
      rw [dif_pos hmem]
      have e : (⟨C.ofQ (C.toQ (Quotient.out h).1), hmem⟩ : C.cocycles 0) = Quotient.out h := by
        apply Subtype.ext
        exact ofQ_toQ _ h0
      rw [e, out_spec h] }

lemma part5 (hC : C.IsChainComplex) :
    Module.finrank ℂ C.codeSpace = 2 ^ Module.finrank (ZMod 2) (C.homology 0) := by
  rw [LinearEquiv.finrank_eq (codeEquiv hC), Module.finrank_fintype_fun_eq_card,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, part6 hC]

end CM3

open CM3 in
/-- **Corollary III.3** (Logical Pauli gates from (co)homology), arXiv:2609.02999v1, p. 11. -/
theorem solution (C : F2Complex) (hC : C.IsChainComplex) :
    (∀ b ∈ C.cycles 0, Preserves (zOp (C.toQ b)) C.codeSpace) ∧
    (∀ a ∈ C.cocycles 0, Preserves (xOp (C.toQ a)) C.codeSpace) ∧
    (∀ b ∈ C.cycles 0, b ∉ C.boundaries 0 →
      ¬ ∃ c : ℂ, ∀ ψ ∈ C.codeSpace, zOp (C.toQ b) *ᵥ ψ = c • ψ) ∧
    (∀ a ∈ C.cocycles 0, a ∉ C.coboundaries 0 →
      ¬ ∃ c : ℂ, ∀ ψ ∈ C.codeSpace, xOp (C.toQ a) *ᵥ ψ = c • ψ) ∧
    Module.finrank ℂ C.codeSpace = 2 ^ Module.finrank (ZMod 2) (C.homology 0) ∧
    Module.finrank (ZMod 2) (C.homology 0) = Module.finrank (ZMod 2) (C.cohomology 0) :=
  ⟨fun b hb => part1 hC b hb, fun a ha => part2 hC a ha, fun b hb hnb => part3 hC b hb hnb,
    fun a ha hna => part4 hC a ha hna, part5 hC, part6 hC⟩
