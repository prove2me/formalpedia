-- Prove2me | solution 1 for MixedTomoReduction.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:02:44.365202+00:00
-- url     : https://prove2.me/submissions/1edd75da-5f64-4ec5-a86f-b12faefc9a57

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder
open Classical

namespace MixedTomoReduction

lemma l36_syt_code_inj {n : ℕ} {L : YoungDiagram} (S S' : SYT n L) (h : S.code = S'.code) :
    S = S' := by
  apply Subtype.ext
  funext c
  have := congrFun h c.val
  simp only [SYT.code, dif_pos c.property] at this
  exact Option.some_injective _ this

lemma l36_ssyt_code_inj {t : ℕ} {L : YoungDiagram} (S S' : SSYT L t) (h : S.code = S'.code) :
    S = S' := by
  apply Subtype.ext
  funext c
  have := congrFun h c.val
  simp only [SSYT.code, dif_pos c.property] at this
  exact Option.some_injective _ this

lemma l36_sigma_eq {d n : ℕ} {L : PartIdx n d} {S S' : SYT n L.val} {T T' : SSYT L.val d} :
    (⟨L, (S, T)⟩ : SchurIdx d n) = ⟨L, (S', T')⟩ ↔ S = S' ∧ T = T' := by
  constructor
  · intro h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Prod.mk.inj h2
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A diagram of height `≤ r` in `partitions n d` lies in `partitions n r`. -/
lemma l36_mem_partitions {n d r : ℕ} (L : YoungDiagram) (hL : L ∈ partitions n d)
    (hh : height L ≤ r) : L ∈ partitions n r := by
  unfold partitions at hL ⊢
  rw [Finset.mem_filter] at hL ⊢
  refine ⟨?_, hL.2⟩
  have hbox : ∀ c ∈ L.cells, c.2 < n := by
    have h1 := hL.1
    unfold diagramsInBox at h1
    obtain ⟨S, hS, hLS⟩ := Finset.mem_biUnion.mp h1
    by_cases hs : IsLowerSet (S : Set (ℕ × ℕ))
    · rw [dif_pos hs, Finset.mem_singleton] at hLS
      intro c hc
      have hc' : c ∈ S := by rw [hLS] at hc; exact hc
      have := Finset.mem_powerset.mp hS hc'
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at this
      exact this.2
    · rw [dif_neg hs] at hLS
      exact absurd hLS (Finset.notMem_empty _)
  unfold diagramsInBox
  refine Finset.mem_biUnion.mpr ⟨L.cells, ?_, ?_⟩
  · rw [Finset.mem_powerset]
    intro c hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, hbox c hc⟩
    have h1 : c.1 < L.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
    have h2 : L.colLen c.2 ≤ L.colLen 0 := L.colLen_anti 0 c.2 (Nat.zero_le _)
    unfold height at hh
    omega
  · rw [dif_pos L.isLowerSet, Finset.mem_singleton]

/-- There is a semistandard tableau of shape `L` with entries `< r` when `height L ≤ r`. -/
lemma l36_ssyt_nonempty {r : ℕ} (L : YoungDiagram) (hh : height L ≤ r) :
    Nonempty (SSYT L r) := by
  refine ⟨⟨fun c => ⟨c.val.1, ?_⟩, ?_, ?_⟩⟩
  · have h1 : c.val.1 < L.colLen c.val.2 := YoungDiagram.mem_iff_lt_colLen.mp c.property
    have h2 : L.colLen c.val.2 ≤ L.colLen 0 := L.colLen_anti 0 c.val.2 (Nat.zero_le _)
    unfold height at hh
    omega
  · intro a b hab _
    exact Fin.mk_le_mk.mpr (le_of_eq hab)
  · intro a b _ hab
    exact Fin.mk_lt_mk.mpr hab

/-- The Kraus operator `K_{λST}` on a row with `x = (λ, S_x, T_x)`: it is supported on the single
column `(λ, S, T_x)`. -/
lemma l36_kraus_same {d r n : ℕ} (Lk : PartIdx n d) (Sk : SYT n Lk.val) (Tk : SSYT Lk.val r)
    (Sx : SYT n Lk.val) (Tx : SSYT Lk.val d) (z : SchurIdx r n) (u : SchurIdx d n) :
    krausOp (r := r) ⟨Lk, (Sk, Tk)⟩ (⟨Lk, (Sx, Tx)⟩, z) u =
      if u = ⟨Lk, (Sk, Tx)⟩ then
        (if z.2.2.code = Tk.code then
          eprCoef (⟨Lk, (Sx, Tx)⟩ : SchurIdx d n) z *
            (((Real.sqrt (weylDim Lk.val r))⁻¹ : ℝ) : ℂ)
        else 0)
      else 0 := by
  obtain ⟨Lu, Su, Tu⟩ := u
  unfold krausOp
  by_cases hLu : Lu = Lk
  · subst hLu
    by_cases hS : Su = Sk
    · subst hS
      by_cases hT : Tu = Tx
      · subst hT
        rw [if_pos rfl]
        by_cases hz : z.2.2.code = Tk.code
        · rw [if_pos ⟨rfl, rfl, rfl, hz, rfl⟩, if_pos hz]
        · rw [if_neg (fun h => hz h.2.2.2.1), if_neg hz]
      · rw [if_neg (fun h => hT (l36_ssyt_code_inj _ _ h.2.2.2.2).symm), if_neg]
        intro h
        exact hT (l36_sigma_eq.mp h).2
    · rw [if_neg (fun h => hS (l36_syt_code_inj _ _ h.2.2.1)), if_neg]
      intro h
      exact hS (l36_sigma_eq.mp h).1
  · rw [if_neg (fun h => hLu h.1), if_neg]
    intro h
    exact hLu (congrArg Sigma.fst h)

lemma l36_kraus_ne {d r n : ℕ} (k : KrausIdx d r n) (x : SchurIdx d n) (z : SchurIdx r n)
    (u : SchurIdx d n) (h : ¬ x.1 = k.1) : krausOp (r := r) k (x, z) u = 0 := by
  unfold krausOp
  rw [if_neg (fun h' => h h'.2.1)]

/-- The coefficient `c(x, z)` collapses onto the unique `z = (λ, S_x, T)`. -/
lemma l36_coef {d r n : ℕ} (Lv : YoungDiagram) (hLd : Lv ∈ partitions n d)
    (hLr : Lv ∈ partitions n r) (Tk : SSYT Lv r) (Sx : SYT n Lv) (Tx : SSYT Lv d)
    (z : SchurIdx r n) :
    (if z.2.2.code = Tk.code then
        eprCoef (⟨⟨Lv, hLd⟩, (Sx, Tx)⟩ : SchurIdx d n) z *
          (((Real.sqrt (weylDim Lv r))⁻¹ : ℝ) : ℂ)
      else 0) =
      if z = ⟨⟨Lv, hLr⟩, (Sx, Tk)⟩ then
        (((Real.sqrt (specht n Lv))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (weylDim Lv r))⁻¹ : ℝ) : ℂ)
      else 0 := by
  obtain ⟨⟨Lz, hLz⟩, Sz, Tz⟩ := z
  by_cases hLv : Lz = Lv
  · subst hLv
    by_cases hS : Sz = Sx
    · subst hS
      by_cases hT : Tz = Tk
      · subst hT
        rw [if_pos rfl, if_pos rfl]
        unfold eprCoef
        rw [if_pos ⟨rfl, rfl⟩]
      · rw [if_neg (fun h => hT (l36_ssyt_code_inj _ _ h)), if_neg]
        intro h
        exact hT (l36_sigma_eq.mp h).2
    · have hne : ¬ (⟨⟨Lz, hLz⟩, (Sz, Tz)⟩ : SchurIdx r n) = ⟨⟨Lz, hLr⟩, (Sx, Tk)⟩ := by
        intro h
        exact hS (l36_sigma_eq.mp h).1
      rw [if_neg hne]
      split_ifs
      · unfold eprCoef
        rw [if_neg (fun h => hS (l36_syt_code_inj _ _ h.2).symm), zero_mul]
      · rfl
  · have hne : ¬ (⟨⟨Lz, hLz⟩, (Sz, Tz)⟩ : SchurIdx r n) = ⟨⟨Lv, hLr⟩, (Sx, Tk)⟩ := by
      intro h
      have := congrArg (fun w : SchurIdx r n => w.1.val) h
      exact hLv this
    rw [if_neg hne]
    split_ifs
    · unfold eprCoef
      rw [if_neg (fun h => hLv h.1.symm), zero_mul]
    · rfl

lemma l36_postWSS_same {d n : ℕ} (T : SchurTransform d n) (ρ : Op (Fin d)) (L : PartIdx n d)
    (S S' : SYT n L.val) (t t' : SSYT L.val d) :
    postWSS T ρ L ⟨L, (S, t)⟩ ⟨L, (S', t')⟩ =
      (if S.code = S'.code then ((specht n L.val : ℂ))⁻¹ else 0) * (schurS T L ρ)⁻¹ *
        T.ν L ρ t t' := by
  unfold postWSS blockQ
  rw [if_pos ⟨rfl, rfl⟩, dif_pos rfl]
  rfl

lemma l36_postWSS_ne {d n : ℕ} (T : SchurTransform d n) (ρ : Op (Fin d)) (L : PartIdx n d)
    (x y : SchurIdx d n) (h : ¬ (x.1 = L ∧ y.1 = L)) : postWSS T ρ L x y = 0 := by
  unfold postWSS
  rw [if_neg h]

end MixedTomoReduction

open MixedTomoReduction

/-- Lemma 3.6 (p. 23): `tr_{Y′P′Q′}(Φ^{d,r}_Purify(ρ|λ)) = ρ|λ`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) (T : SchurTransform d n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (L : PartIdx n d)
    (hL : height L.val ≤ r) :
    traceB1 (purifySchur (r := r) (postWSS T ρ L)) = postWSS T ρ L := by
  obtain ⟨Lv, hLd⟩ := L
  have hLr : Lv ∈ partitions n r := l36_mem_partitions Lv hLd hL
  set ψ := postWSS T ρ ⟨Lv, hLd⟩ with hψ
  set w : ℂ := (((Real.sqrt (weylDim Lv r))⁻¹ : ℝ) : ℂ) with hw
  set e : ℂ := (((Real.sqrt (specht n Lv))⁻¹ : ℝ) : ℂ) with he
  have hWpos : 0 < weylDim Lv r := by
    haveI := l36_ssyt_nonempty (r := r) Lv hL
    exact Fintype.card_pos
  -- one Kraus operator
  have hk : ∀ k : KrausIdx d r n,
      traceB1 (krausOp k * ψ * (krausOp k).conjTranspose) =
        if k.1 = ⟨Lv, hLd⟩ then
          (((specht n Lv : ℂ) * (weylDim Lv r : ℂ))⁻¹) • ψ else 0 := by
    rintro ⟨Lk, Sk, Tk⟩
    ext ⟨Lx, Sx, Tx⟩ ⟨Ly, Sy, Ty⟩
    simp only [traceB1, Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases hx : Lx = Lk
    · subst hx
      by_cases hy : Ly = Lx
      · subst hy
        -- collapse the sums over `u` and `v`
        have hu : ∀ z v, (∑ u, krausOp (r := r) ⟨Ly, (Sk, Tk)⟩ (⟨Ly, (Sx, Tx)⟩, z) u * ψ u v) =
            (if z.2.2.code = Tk.code then
              eprCoef (⟨Ly, (Sx, Tx)⟩ : SchurIdx d n) z *
                (((Real.sqrt (weylDim Ly.val r))⁻¹ : ℝ) : ℂ) else 0) * ψ ⟨Ly, (Sk, Tx)⟩ v := by
          intro z v
          simp_rw [l36_kraus_same]
          rw [Finset.sum_eq_single (⟨Ly, (Sk, Tx)⟩ : SchurIdx d n)]
          · rw [if_pos rfl]
          · intro u _ hu
            rw [if_neg hu, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hu]
        have hv : ∀ z, (∑ v, (if z.2.2.code = Tk.code then
              eprCoef (⟨Ly, (Sx, Tx)⟩ : SchurIdx d n) z *
                (((Real.sqrt (weylDim Ly.val r))⁻¹ : ℝ) : ℂ) else 0) * ψ ⟨Ly, (Sk, Tx)⟩ v *
              star (krausOp (r := r) ⟨Ly, (Sk, Tk)⟩ (⟨Ly, (Sy, Ty)⟩, z) v)) =
            (if z.2.2.code = Tk.code then
              eprCoef (⟨Ly, (Sx, Tx)⟩ : SchurIdx d n) z *
                (((Real.sqrt (weylDim Ly.val r))⁻¹ : ℝ) : ℂ) else 0) *
              ψ ⟨Ly, (Sk, Tx)⟩ ⟨Ly, (Sk, Ty)⟩ *
              star (if z.2.2.code = Tk.code then
                eprCoef (⟨Ly, (Sy, Ty)⟩ : SchurIdx d n) z *
                  (((Real.sqrt (weylDim Ly.val r))⁻¹ : ℝ) : ℂ) else 0) := by
          intro z
          simp_rw [l36_kraus_same]
          rw [Finset.sum_eq_single (⟨Ly, (Sk, Ty)⟩ : SchurIdx d n)]
          · rw [if_pos rfl]
          · intro v _ hv
            rw [if_neg hv, star_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hv]
        by_cases hLk : Ly = ⟨Lv, hLd⟩
        · subst hLk
          rw [if_pos rfl, Matrix.smul_apply, smul_eq_mul]
          simp_rw [l36_coef Lv hLd hLr Tk]
          rw [hψ, l36_postWSS_same, l36_postWSS_same, if_pos rfl]
          -- the sum over `z`
          rw [Finset.sum_eq_single (⟨⟨Lv, hLr⟩, (Sx, Tk)⟩ : SchurIdx r n)]
          · rw [if_pos rfl]
            by_cases hS : Sx = Sy
            · subst hS
              rw [if_pos rfl, if_pos rfl]
              have hspecht : (specht n Lv : ℂ) ≠ 0 := by
                have : 0 < specht n Lv := Fintype.card_pos_iff.mpr ⟨Sx⟩
                exact_mod_cast this.ne'
              have hweyl : (weylDim Lv r : ℂ) ≠ 0 := by exact_mod_cast hWpos.ne'
              have h1 : star ((((Real.sqrt (specht n Lv))⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt (weylDim Lv r))⁻¹ : ℝ) : ℂ)) =
                  (((Real.sqrt (specht n Lv))⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt (weylDim Lv r))⁻¹ : ℝ) : ℂ) := by
                simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
              rw [h1]
              have h2 : ((((Real.sqrt (specht n Lv))⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt (weylDim Lv r))⁻¹ : ℝ) : ℂ)) *
                  ((((Real.sqrt (specht n Lv))⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt (weylDim Lv r))⁻¹ : ℝ) : ℂ)) =
                  ((specht n Lv : ℂ) * (weylDim Lv r : ℂ))⁻¹ := by
                rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
                have hs0 : (0 : ℝ) ≤ (specht n Lv : ℝ) := Nat.cast_nonneg _
                have hw0 : (0 : ℝ) ≤ (weylDim Lv r : ℝ) := Nat.cast_nonneg _
                have e1 : (Real.sqrt (specht n Lv))⁻¹ * (Real.sqrt (weylDim Lv r))⁻¹ *
                    ((Real.sqrt (specht n Lv))⁻¹ * (Real.sqrt (weylDim Lv r))⁻¹) =
                    ((specht n Lv : ℝ) * (weylDim Lv r : ℝ))⁻¹ := by
                  rw [show (Real.sqrt (specht n Lv))⁻¹ * (Real.sqrt (weylDim Lv r))⁻¹ *
                      ((Real.sqrt (specht n Lv))⁻¹ * (Real.sqrt (weylDim Lv r))⁻¹) =
                      ((Real.sqrt (specht n Lv) * Real.sqrt (specht n Lv)) *
                        (Real.sqrt (weylDim Lv r) * Real.sqrt (weylDim Lv r)))⁻¹ by
                      simp only [mul_inv]; ring]
                  rw [Real.mul_self_sqrt hs0, Real.mul_self_sqrt hw0]
                rw [e1]
                push_cast
                try rfl
              calc _ = (((((Real.sqrt (specht n Lv))⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt (weylDim Lv r))⁻¹ : ℝ) : ℂ)) *
                    ((((Real.sqrt (specht n Lv))⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt (weylDim Lv r))⁻¹ : ℝ) : ℂ))) *
                    (((specht n Lv : ℂ))⁻¹ * (schurS T ⟨Lv, hLd⟩ ρ)⁻¹ *
                      T.ν ⟨Lv, hLd⟩ ρ Tx Ty) := by ring
                _ = _ := by rw [h2]
            · have hne : ¬ (⟨⟨Lv, hLr⟩, (Sx, Tk)⟩ : SchurIdx r n) = ⟨⟨Lv, hLr⟩, (Sy, Tk)⟩ := by
                intro h
                exact hS (l36_sigma_eq.mp h).1
              rw [if_neg hne, star_zero, mul_zero]
              rw [if_neg (fun h => hS (l36_syt_code_inj _ _ h)), zero_mul, zero_mul, mul_zero]
          · intro z _ hz
            rw [if_neg hz, zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hLk, Matrix.zero_apply]
          apply Finset.sum_eq_zero
          intro z _
          rw [hψ, l36_postWSS_ne _ _ _ _ _ (fun h => hLk h.1), mul_zero, zero_mul]
      · -- `y` lies in another block
        rw [Finset.sum_eq_zero]
        · by_cases hLk : Lx = ⟨Lv, hLd⟩
          · subst hLk
            rw [if_pos rfl, Matrix.smul_apply, hψ,
              l36_postWSS_ne _ _ _ _ _ (fun h => hy h.2), smul_zero]
          · rw [if_neg hLk, Matrix.zero_apply]
        · intro z _
          apply Finset.sum_eq_zero
          intro v _
          rw [l36_kraus_ne _ _ _ _ (fun h => hy h), star_zero, mul_zero]
    · -- `x` lies in another block
      rw [Finset.sum_eq_zero]
      · by_cases hLk : Lk = ⟨Lv, hLd⟩
        · subst hLk
          rw [if_pos rfl, Matrix.smul_apply, hψ,
            l36_postWSS_ne _ _ _ _ _ (fun h => hx h.1), smul_zero]
        · rw [if_neg hLk, Matrix.zero_apply]
      · intro z _
        apply Finset.sum_eq_zero
        intro v _
        rw [Finset.sum_eq_zero, zero_mul]
        intro u _
        rw [l36_kraus_ne _ _ _ _ (fun h => hx h), zero_mul]
  -- linearity of the partial trace
  have hlin : traceB1 (purifySchur (r := r) ψ) =
      ∑ k : KrausIdx d r n, traceB1 (krausOp k * ψ * (krausOp k).conjTranspose) := by
    ext x y
    simp only [traceB1, purifySchur, Matrix.sum_apply]
    rw [Finset.sum_comm]
  rw [hlin]
  simp_rw [hk]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨Lv, hLd⟩ : PartIdx n d)]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod]
    by_cases hsp : specht n Lv = 0
    · have hψ0 : ψ = 0 := by
        ext ⟨Lx, Sx, Tx⟩ y
        by_cases hx : Lx = ⟨Lv, hLd⟩
        · subst hx
          have : IsEmpty (SYT n Lv) := Fintype.card_eq_zero_iff.mp hsp
          exact (this.false Sx).elim
        · rw [hψ, l36_postWSS_ne _ _ _ _ _ (fun h => hx h.1), Matrix.zero_apply]
      rw [hψ0, smul_zero, smul_zero]
    · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have h1 : ((Fintype.card (SYT n Lv) * Fintype.card (SSYT Lv r) : ℕ) : ℂ) *
          ((specht n Lv : ℂ) * (weylDim Lv r : ℂ))⁻¹ = 1 := by
        have hs : (specht n Lv : ℂ) ≠ 0 := by exact_mod_cast hsp
        have hw' : (weylDim Lv r : ℂ) ≠ 0 := by exact_mod_cast hWpos.ne'
        unfold specht at hs
        unfold weylDim at hw'
        unfold specht weylDim
        push_cast
        field_simp
      rw [h1, one_smul]
  · intro L' _ hL'
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg hL']
  · intro h; exact absurd (Finset.mem_univ _) h
