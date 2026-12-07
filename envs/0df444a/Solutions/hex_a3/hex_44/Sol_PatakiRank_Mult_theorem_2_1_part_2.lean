-- Prove2me | solution 1 for PatakiRank.Mult.theorem_2_1_part_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:13:20.398127+00:00
-- url     : https://prove2.me/submissions/92ae4966-4ce6-4285-9c3c-28aa8798bc23

import Mathlib
import Definitions.hex_73.hex_3f.Def_BurerMonteiro_RankIncrease_SDP
import Definitions.hex_ec.hex_e2.Def_ProjLikeRetr_Spectral_SpectralSet
import Definitions.hex_c6.hex_de.Def_PatakiRank_Mult_Setting
open Matrix BurerMonteiro.RankIncrease ProjLikeRetr.Spectral

open PatakiRank
open PatakiRank.Mult

/-- Theorem 2.1, part 2 (p. 342): if `(y, Z) ∈ G` for a face `G` of the feasible set of (1.2),
then `t(rank Z) ≤ t(n) − m + dim G`. -/
theorem solution {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, (A i).IsSymm)
    (G : Set ((Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ))
    (hG : IsFace {yZ | IsDualFeasible C A yZ.2 yZ.1} G)
    (y : Fin m → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (hyZ : (y, Z) ∈ G) :
    ((tri Z.rank : ℕ) : ℤ) ≤ (tri n : ℤ) - m + convDim G := by
      classical
      obtain ⟨hGS, hGconv, hGface⟩ := hG
      obtain ⟨hZeq, hZpsd⟩ := (hGS hyZ : IsDualFeasible C A Z y)
      obtain ⟨hH, -⟩ := id hZpsd
      let Uu := hH.eigenvectorUnitary
      let U : Matrix (Fin n) (Fin n) ℝ := (Uu : Matrix (Fin n) (Fin n) ℝ)
      let d : Fin n → ℝ := hH.eigenvalues
      have hd0 : ∀ i, 0 ≤ d i := fun i => hZpsd.eigenvalues_nonneg i
      have hstarU : star U = Uᵀ := by
        simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hUU : Uᵀ * U = 1 := by rw [← hstarU]; exact Unitary.coe_star_mul_self Uu
      have hUU' : U * Uᵀ = 1 := by rw [← hstarU]; exact Unitary.coe_mul_star_self Uu
      have hZU : Z = U * diagonal d * Uᵀ := by
        have := hH.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at this
        rw [← hstarU]
        have e : (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℝ) = d := by ext i; simp [d]
        rw [e] at this
        exact this
      -- perturbation lemma
      have hpert : ∀ N : Matrix (Fin n) (Fin n) ℝ, Nᵀ = N → (∀ i j, d i = 0 → N i j = 0) →
          ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, |s| ≤ t → (diagonal d + s • N).PosSemidef := by
        intro N hNs hN0
        let R : Fin n → ℝ := fun i => ∑ j, |N i j|
        have hev : ∀ i, ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t * R i ≤ d i := by
          intro i
          rcases (hd0 i).lt_or_eq with h | h
          · have ht : Filter.Tendsto (fun t : ℝ => t * R i) (nhds 0) (nhds 0) := by
              have := (Filter.tendsto_id (x := nhds (0:ℝ))).mul_const (R i)
              simpa using this
            exact nhdsWithin_le_nhds ((ht.eventually (gt_mem_nhds h)).mono fun t ht => ht.le)
          · have hR : R i = 0 := by simp [R, hN0 i _ h.symm]
            exact Filter.Eventually.of_forall fun t => by rw [hR, ← h]; simp
        obtain ⟨t, ht, htpos⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
        refine ⟨t, htpos, fun s hs => ?_⟩
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
        · unfold Matrix.IsHermitian
          rw [conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul,
            diagonal_transpose, hNs]
        · intro x
          have hsym : ∀ i j, N j i = N i j := fun i j => by
            have := congrFun (congrFun hNs i) j
            simpa [transpose_apply] using this
          have h1 : star x ⬝ᵥ ((diagonal d + s • N) *ᵥ x) =
              ∑ i, d i * x i ^ 2 + ∑ i, ∑ j, s * (x i * N i j * x j) := by
            rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul]
            simp only [dotProduct, mulVec, diagonal_apply, smul_eq_mul, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              simp [ite_mul, Finset.sum_ite_eq]
              ring
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              ring
          have h2 : ∀ i j, -(|s| * |N i j| * (x i ^ 2 + x j ^ 2) / 2) ≤ s * (x i * N i j * x j) := by
            intro i j
            have e : |s * (x i * N i j * x j)| = (|s| * |N i j|) * (|x i| * |x j|) := by
              rw [abs_mul, abs_mul, abs_mul]; ring
            have h22 : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
              have := two_mul_le_add_sq |x i| |x j|
              rw [sq_abs, sq_abs] at this
              linarith
            have h23 : (|s| * |N i j|) * (|x i| * |x j|) ≤ (|s| * |N i j|) * ((x i ^ 2 + x j ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left h22 (by positivity)
            have := neg_abs_le (s * (x i * N i j * x j))
            rw [e] at this
            linarith
          have h3 : ∑ i, ∑ j, |s| * |N i j| * (x i ^ 2 + x j ^ 2) / 2 = |s| * ∑ i, R i * x i ^ 2 := by
            have e1 : ∑ i, ∑ j, |s| * |N i j| * (x i ^ 2 + x j ^ 2) / 2 =
                (|s| / 2) * (∑ i, ∑ j, |N i j| * x i ^ 2) + (|s| / 2) * (∑ i, ∑ j, |N i j| * x j ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
            have e2 : ∑ i, ∑ j, |N i j| * x j ^ 2 = ∑ i, ∑ j, |N i j| * x i ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hsym]
            have e3 : ∑ i, ∑ j, |N i j| * x i ^ 2 = ∑ i, R i * x i ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [R, Finset.sum_mul]
            rw [e1, e2, e3]; ring
          have h4 : |s| * ∑ i, R i * x i ^ 2 ≤ ∑ i, d i * x i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            have hR : 0 ≤ R i := Finset.sum_nonneg fun j _ => abs_nonneg _
            have : |s| * R i ≤ d i := le_trans (mul_le_mul_of_nonneg_right hs hR) (ht i)
            have hx : 0 ≤ x i ^ 2 := sq_nonneg _
            nlinarith
          have h5 : -(∑ i, ∑ j, |s| * |N i j| * (x i ^ 2 + x j ^ 2) / 2) ≤
              ∑ i, ∑ j, s * (x i * N i j * x j) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun j _ => h2 i j
          rw [h1]
          linarith
      let Sf : Finset (Fin n) := Finset.univ.filter (fun i => d i ≠ 0)
      let Q : Finset (Sym2 (Fin n)) := Finset.univ \ Sf.sym2
      let M : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun u => Uᵀ * (∑ i, u i • A i) * U
      have hMadd : ∀ u v, M (u + v) = M u + M v := by
        intro u v
        simp only [M, Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
      have hMsmul : ∀ (c : ℝ) u, M (c • u) = c • M u := by
        intro c u
        simp only [M, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mul_smul,
          Matrix.smul_mul]
      have hMsym : ∀ u, (M u)ᵀ = M u := by
        intro u
        simp only [M, transpose_mul, transpose_transpose, Matrix.transpose_sum, transpose_smul,
          fun i => (hA i).eq, Matrix.mul_assoc]
      let L : (Fin m → ℝ) →ₗ[ℝ] (Q → ℝ) :=
        { toFun := fun u q => M u q.1.out.1 q.1.out.2
          map_add' := fun u v => by ext q; simp [hMadd]
          map_smul' := fun c u => by ext q; simp [hMsmul] }
      have hker : ∀ u ∈ LinearMap.ker L, ∀ i j, d i = 0 → M u i j = 0 := by
        intro u hu i j hi
        have hq : s(i, j) ∈ Q := by
          simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_sym2_iff, not_forall]
          exact ⟨i, Sym2.mem_mk_left i j, by simp [Sf, hi]⟩
        have h0 : M u (s(i, j)).out.1 (s(i, j)).out.2 = 0 := congrFun (LinearMap.mem_ker.mp hu) ⟨_, hq⟩
        have hout : Quot.mk (Sym2.Rel (Fin n)) (Quot.out s(i, j)) = s(i, j) := Quot.out_eq _
        generalize Quot.out s(i, j) = p at hout h0
        obtain ⟨a, b⟩ := p
        rcases (Sym2.eq_iff.mp hout : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h0
        · have := congrFun (congrFun (hMsym u) a) b
          simp only [transpose_apply] at this h0
          rw [this]; exact h0
      have hconj : ∀ X : Matrix (Fin n) (Fin n) ℝ, U * (Uᵀ * X * U) * Uᵀ = X := by
        intro X
        simp only [← Matrix.mul_assoc]
        rw [hUU', Matrix.one_mul, Matrix.mul_assoc, hUU', Matrix.mul_one]
      have hpsd : ∀ u ∈ LinearMap.ker L, ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, |s| ≤ t →
          (Z + s • ∑ i, u i • A i).PosSemidef := by
        intro u hu
        obtain ⟨t, ht, hts⟩ := hpert (M u) (hMsym u) (hker u hu)
        refine ⟨t, ht, fun s hs => ?_⟩
        have e : Z + s • ∑ i, u i • A i = U * (diagonal d + s • M u) * Uᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul, ← hZU, Matrix.mul_smul, Matrix.smul_mul, hconj]
        rw [e]
        have := (hts s hs).mul_mul_conjTranspose_same U
        rwa [conjTranspose_eq_transpose_of_trivial] at this
      -- membership in the dual feasible set
      have hslack : ∀ (u : Fin m → ℝ) (c : ℝ), slack C A (y + c • u) = Z - c • ∑ i, u i • A i := by
        intro u c
        have hZeq' : Z = slack C A y := hZeq
        rw [hZeq']
        simp only [slack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
          mul_smul, ← Finset.smul_sum]
        abel
      have hmemD : ∀ u ∈ LinearMap.ker L, ∀ t : ℝ, (∀ s : ℝ, |s| ≤ t →
          (Z + s • ∑ i, u i • A i).PosSemidef) → ∀ c : ℝ, |c| ≤ t →
          (y + c • u, Z - c • ∑ i, u i • A i) ∈ {yZ : (Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ |
            IsDualFeasible C A yZ.2 yZ.1} := by
        intro u hu t hts c hc
        refine ⟨(hslack u c).symm, ?_⟩
        have := hts (-c) (by rwa [abs_neg])
        simpa [neg_smul, ← sub_eq_add_neg] using this
      let K := LinearMap.ker L
      let k := Module.finrank ℝ K
      let b := Module.finBasis ℝ K
      choose t ht hts using fun j : Fin k => hpsd (b j : Fin m → ℝ) (b j).2
      let w : Fin k → (Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
        fun j => (t j • (b j : Fin m → ℝ), -(t j • ∑ i, (b j : Fin m → ℝ) i • A i))
      have hwG : ∀ j, (y, Z) + w j ∈ G := by
        intro j
        have h1 := hmemD _ (b j).2 (t j) (hts j) (t j) (by rw [abs_of_pos (ht j)])
        have h2 := hmemD _ (b j).2 (t j) (hts j) (-t j) (by rw [abs_neg, abs_of_pos (ht j)])
        have e1 : (y, Z) + w j = (y + t j • (b j : Fin m → ℝ), Z - t j • ∑ i, (b j : Fin m → ℝ) i • A i) := by
          simp [w, sub_eq_add_neg]
        have e2 : (y, Z) - w j = (y + (-t j) • (b j : Fin m → ℝ), Z - (-t j) • ∑ i, (b j : Fin m → ℝ) i • A i) := by
          simp [w, sub_eq_add_neg, neg_smul]
        rw [← e1] at h1
        rw [← e2] at h2
        refine (hGface (y, Z) hyZ _ h1 _ h2 ?_).1
        rw [add_add_sub_cancel, ← two_smul ℝ (y, Z), smul_smul]
        norm_num
      let v : Fin (k + 1) → (Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
        Fin.cons (y, Z) (fun j => (y, Z) + w j)
      have hvG : ∀ i, v i ∈ G := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [v] using hyZ
        · simpa [v] using hwG j
      have hb : LinearIndependent ℝ (fun j => (b j : Fin m → ℝ)) :=
        b.linearIndependent.map' K.subtype K.ker_subtype
      have hbt : LinearIndependent ℝ (fun j => t j • (b j : Fin m → ℝ)) := by
        have := hb.units_smul (fun j => Units.mk0 (t j) (ht j).ne')
        convert this using 1
        funext j
        simp [Units.smul_def]
      have hw : LinearIndependent ℝ w := by
        apply LinearIndependent.of_comp (LinearMap.fst ℝ _ _)
        exact hbt
      have haff : AffineIndependent ℝ v := by
        rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
        have hinj : Function.Injective (fun i : {x : Fin (k + 1) // x ≠ 0} => i.1.pred i.2) := by
          intro a a' h
          apply Subtype.ext
          simpa using congrArg Fin.succ h
        have e : (fun i : {x : Fin (k + 1) // x ≠ 0} => v i -ᵥ v 0) =
            w ∘ (fun i : {x : Fin (k + 1) // x ≠ 0} => i.1.pred i.2) := by
          funext ⟨i, hi⟩
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
          simp [v]
        rw [e]
        exact hw.comp _ hinj
      have hbdd : BddAbove {p : ℕ | ∃ v : Fin p → (Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ,
          (∀ i, v i ∈ G) ∧ AffineIndependent ℝ v} := by
        refine ⟨Module.finrank ℝ ((Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ) + 1, ?_⟩
        rintro p ⟨v, -, hv⟩
        have := hv.card_le_finrank_succ
        simp only [Fintype.card_fin] at this
        exact this.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      have hconv : (k : ℤ) ≤ convDim G := by
        unfold convDim
        have := le_csSup hbdd ⟨v, hvG, haff⟩
        omega
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [Module.finrank_fin_fun] at hrn
      have hrange : Module.finrank ℝ (LinearMap.range L) ≤ Q.card := by
        refine (Submodule.finrank_le _).trans_eq ?_
        simp
      have htri : ∀ r : ℕ, Nat.choose (r + 1) 2 = tri r := by
        intro r
        rw [Nat.choose_two_right]
        simp [tri, Nat.mul_comm]
      have hQ : Q.card + tri Sf.card = tri n := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Sf.sym2)
        rw [Finset.card_sym2, htri, ← Finset.sym2_univ, Finset.card_sym2, Finset.card_univ,
          Fintype.card_fin, htri] at h
        exact h
      have hrank : Z.rank = Sf.card := by
        rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
      rw [hrank]
      have hk : Module.finrank ℝ (LinearMap.ker L) = k := rfl
      omega
