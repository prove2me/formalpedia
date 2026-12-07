-- Prove2me | solution 1 for MinVolEllipsoid.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:12:54.05515+00:00
-- url     : https://prove2.me/submissions/da9fb319-3c3d-471a-9f19-b1c9882a54b0

import Mathlib
import Definitions.hex_84.hex_ea.Def_MinVolEllipsoid_Supplement_polytope
import Definitions.hex_13.hex_de.Def_MinVolEllipsoid_Supplement_logVolSdp
import Definitions.hex_e1.hex_4a.Def_MinVolEllipsoid_Supplement_logVolSmvie

open MinVolEllipsoid
open MinVolEllipsoid.Supplement

/-- **Theorem 3** (Mittal & Hanasusanto, arXiv:1807.07507v4, Theorem 3, p.11).

If `𝒫` is a polytope defined as in (10), then `Vol(ℰ_sdp) ≤ Vol(ℰ_smvie)`.

Stated as the comparison of the logarithms of the two volumes, i.e. of the optimal values that
define them: the optimal value of the SDP (12) (`log Vol(ℰ_sdp) = −log det A` at an optimum, with
`Vol(ℰ(A, b)) = 1/det A`, p.5) is at most the optimal value of (28) (`log Vol(ℰ_smvie)`,
Appendix B.1, p.31).

**Formalization Note** `𝒫 = {x : Sx ≤ t}` is assumed to satisfy Assumption 1 (compact, convex,
full-dimensional), the paper's standing assumption (p.1), under which `ℰ_sdp` and `ℰ_smvie` are
defined. Both sides are `EReal` optimal values (`logVolSdp`, `logVolSmvie`); `log` is increasing, so
the inequality of logarithms is the inequality of volumes. Attainment of the optima is not
assumed. -/
theorem solution {n m : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ)
    (hPc : IsCompact (polytope S t)) (hPcv : Convex ℝ (polytope S t))
    (hPi : (interior (polytope S t)).Nonempty) :
    logVolSdp S t ≤ logVolSmvie S t := by
      classical
      open Matrix in
      open scoped MatrixOrder in
      rcases Nat.eq_zero_or_pos n with hn0 | hn
      · subst hn0
        have h1 : logVolSdp S t ≤ ((-Real.log (1 : Matrix (Fin 0) (Fin 0) ℝ).det : ℝ) : EReal) := by
          unfold logVolSdp
          refine iInf_le_of_le 1 (iInf_le_of_le 0 (iInf_le_of_le 0 (iInf_le_of_le 0
            (iInf_le_of_le 0 (iInf_le_of_le 0 (iInf_le_of_le ⟨PosDef.one, ?_⟩ le_rfl))))))
          refine ⟨fun _ _ => le_rfl, by simp [IsSymm], ?_, ?_⟩
          · rw [posSemidef_iff_dotProduct_mulVec]
            refine ⟨?_, ?_⟩
            · ext i j
              rcases i with i | i
              · exact i.elim0
              rcases j with j | j
              · exact j.elim0
              simp [MinVolEllipsoid.borderedMatrix]
            · intro x
              simp [dotProduct, mulVec, Fintype.sum_sum_type, MinVolEllipsoid.borderedMatrix]
              exact mul_self_nonneg _
          · have : MinVolEllipsoid.ineq3Right (1 : Matrix (Fin 0) (Fin 0) ℝ) 0 0 0 0 = 0 := by
              ext i j
              rcases i with (i | i) | i
              · exact i.elim0
              · rcases j with (j | j) | j
                · exact j.elim0
                · simp [MinVolEllipsoid.ineq3Right, MinVolEllipsoid.borderedMatrix]
                · exact j.elim0
              · exact i.elim0
            rw [this]; exact PosSemidef.zero
        have h2 : ((Real.log (1 : Matrix (Fin 0) (Fin 0) ℝ).det : ℝ) : EReal) ≤ logVolSmvie S t := by
          unfold logVolSmvie
          refine le_iSup_of_le 1 (le_iSup_of_le 0 (le_iSup_of_le ⟨PosDef.one, ?_⟩ le_rfl))
          intro j; simp
        exact h1.trans (by simpa using h2)
      have hnR : (0:ℝ) < n := by exact_mod_cast hn
      have hsw : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ),
          (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
        intro M x y
        rw [mulVec_transpose, dotProduct_comm x, ← dotProduct_mulVec, dotProduct_comm]
      -- existence of a maximizer
      have hmax : ∃ C : Matrix (Fin n) (Fin n) ℝ, ∃ d : Fin n → ℝ,
          (∀ j, √((Cᵀ *ᵥ S j) ⬝ᵥ (Cᵀ *ᵥ S j)) + n * (S j ⬝ᵥ d) ≤ n * t j) ∧ 0 < C.det ∧
          ∀ (C' : Matrix (Fin n) (Fin n) ℝ) (d' : Fin n → ℝ),
            (∀ j, √((C'ᵀ *ᵥ S j) ⬝ᵥ (C'ᵀ *ᵥ S j)) + n * (S j ⬝ᵥ d') ≤ n * t j) → C'.det ≤ C.det := by
        classical
        have hcoord : ∀ (v : Fin n → ℝ) k, |v k| ≤ √(v ⬝ᵥ v) := by
          intro v k
          apply Real.abs_le_sqrt
          rw [sq]
          exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
            (Finset.mem_univ k)
        set K : Set (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :=
          {p | ∀ j, √((p.1ᵀ *ᵥ S j) ⬝ᵥ (p.1ᵀ *ᵥ S j)) + n * (S j ⬝ᵥ p.2) ≤ n * t j} with hK
        have hKcl : IsClosed K := by
          simp only [hK, Set.setOf_forall]
          refine isClosed_iInter fun j => isClosed_le ?_ continuous_const
          have h1 : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => p.1ᵀ *ᵥ S j :=
            continuous_fst.matrix_transpose.matrix_mulVec continuous_const
          exact (h1.dotProduct h1).sqrt.add (continuous_const.mul
            (continuous_const.dotProduct continuous_snd))
        obtain ⟨R, hR⟩ : ∃ R, ∀ x ∈ polytope S t, ∀ i, |x i| ≤ R := by
          obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)).1 hPc.isBounded
          refine ⟨r, fun x hx i => ?_⟩
          have := hr hx
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact (norm_le_pi_norm x i).trans this
        have hmemP : ∀ (C : Matrix (Fin n) (Fin n) ℝ) d, (C, d) ∈ K → ∀ (s : ℝ), |s| ≤ 1 → ∀ k,
            d + (s / n) • (C *ᵥ Pi.single k 1) ∈ polytope S t := by
          intro C d hCd s hs k
          show S *ᵥ _ ≤ t
          intro j
          have hj := hCd j
          have e : (S *ᵥ (d + (s / n) • (C *ᵥ Pi.single k 1))) j
              = S j ⬝ᵥ d + (s / n) * (Cᵀ *ᵥ S j) k := by
            rw [mulVec_add, mulVec_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have : (S *ᵥ (C *ᵥ Pi.single k 1)) j = (Cᵀ *ᵥ S j) k := by
              rw [mulVec_mulVec]
              simp only [mulVec, dotProduct, mul_apply, Pi.single_apply, transpose_apply, mul_ite,
                mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
              exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
            rw [this]; rfl
          rw [e]
          have h1 := hcoord (Cᵀ *ᵥ S j) k
          have h2 : (s / n) * (Cᵀ *ᵥ S j) k ≤ |(Cᵀ *ᵥ S j) k| / n := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hnR]
            calc s * (Cᵀ *ᵥ S j) k ≤ |s * (Cᵀ *ᵥ S j) k| := le_abs_self _
              _ = |s| * |(Cᵀ *ᵥ S j) k| := abs_mul _ _
              _ ≤ 1 * |(Cᵀ *ᵥ S j) k| := by gcongr
              _ = _ := one_mul _
          have h3 : |(Cᵀ *ᵥ S j) k| / n ≤ t j - S j ⬝ᵥ d := by
            rw [div_le_iff₀ hnR]; nlinarith
          linarith
        have hsub : K ⊆ (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-(n * R)) (n * R)) ×ˢ
            (Set.univ.pi fun _ => Set.Icc (-R) R) := by
          intro p hp
          obtain ⟨C, d⟩ := p
          have hd : d ∈ polytope S t := by simpa using hmemP C d hp 0 (by simp) ⟨0, hn⟩
          refine ⟨?_, ?_⟩
          · rw [Set.mem_univ_pi]; intro i; rw [Set.mem_univ_pi]; intro k; rw [Set.mem_Icc]
            have hp1 := hR _ (hmemP C d hp 1 (by simp) k) i
            have hm1 := hR _ (hmemP C d hp (-1) (by simp) k) i
            have e : ∀ s : ℝ, (d + (s / n) • (C *ᵥ Pi.single k 1)) i = d i + s / n * C i k := by
              intro s
              simp [mulVec, dotProduct, Pi.single_apply]
            rw [e] at hp1 hm1
            have hCik : C i k = (n / 2) * ((d i + 1 / n * C i k) - (d i + (-1) / n * C i k)) := by
              field_simp; ring
            rw [abs_le] at hp1 hm1
            show -(↑n * R) ≤ C i k ∧ C i k ≤ ↑n * R
            rw [hCik]
            constructor <;> nlinarith
          · rw [Set.mem_univ_pi]; intro i
            exact abs_le.1 (hR d hd i)
        have hKc : IsCompact K := by
          refine IsCompact.of_isClosed_subset ?_ hKcl hsub
          exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
            (isCompact_univ_pi fun _ => isCompact_Icc)
        -- Slater point
        obtain ⟨x0, hx0⟩ := hPi
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx0)
        have hx0P : x0 ∈ polytope S t := hball (Metric.mem_ball_self hε)
        have hslj : ∀ j, (ε / 2) * √(S j ⬝ᵥ S j) + S j ⬝ᵥ x0 ≤ t j := by
          intro j
          rcases (Real.sqrt_nonneg (S j ⬝ᵥ S j)).eq_or_lt with h0 | hpos
          · rw [← h0, mul_zero, zero_add]; exact hx0P j
          · set q := √(S j ⬝ᵥ S j)
            have hy : x0 + (ε / 2 / q) • S j ∈ polytope S t := by
              apply hball
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
              have : ‖S j‖ ≤ q := by
                refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
                rw [Real.norm_eq_abs]; exact hcoord (S j) i
              calc ‖ε / 2 / q‖ * ‖S j‖ ≤ (ε / 2 / q) * q := by
                    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; gcongr
                _ = ε / 2 := by field_simp
                _ < ε := by linarith
            have := hy j
            have e : (S *ᵥ (x0 + (ε / 2 / q) • S j)) j = S j ⬝ᵥ x0 + (ε / 2) * q := by
              rw [mulVec_add, mulVec_smul]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hq : S j ⬝ᵥ S j = q * q := (Real.mul_self_sqrt
                (Finset.sum_nonneg fun k _ => mul_self_nonneg _)).symm
              show S j ⬝ᵥ x0 + ε / 2 / q * (S j ⬝ᵥ S j) = _
              rw [hq]; field_simp
            rw [e] at this; linarith
        set c : ℝ := n * (ε / 2) with hc
        have hc0 : 0 < c := by positivity
        have hslater : (c • (1 : Matrix (Fin n) (Fin n) ℝ), x0) ∈ K := by
          intro j
          simp only
          rw [transpose_smul, transpose_one, smul_mulVec, one_mulVec, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc0.le]
          have := hslj j
          rw [hc]; nlinarith
        obtain ⟨p, hpK, hpmax⟩ := hKc.exists_isMaxOn ⟨_, hslater⟩
          (continuous_fst.matrix_det).continuousOn
        have hdet0 : 0 < (c • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
          rw [det_smul, det_one, mul_one]; positivity
        refine ⟨p.1, p.2, hpK, lt_of_lt_of_le hdet0 (hpmax hslater), fun C' d' h' => ?_⟩
        exact hpmax (show (C', d') ∈ K from h')
      obtain ⟨C, d, hFe, hdet, hopt⟩ := hmax
      -- John decomposition
      have john : ∃ α : Fin m → ℝ, (∀ j, 0 ≤ α j) ∧
          (∀ j, α j * (√((Cᵀ *ᵥ S j) ⬝ᵥ (Cᵀ *ᵥ S j)) + n * (S j ⬝ᵥ d) - n * t j) = 0) ∧
          (∀ a b, ∑ j, α j * ((Cᵀ *ᵥ S j) a * (Cᵀ *ᵥ S j) b) = if a = b then 1 else 0) ∧
          (∀ a, ∑ j, α j * √((Cᵀ *ᵥ S j) ⬝ᵥ (Cᵀ *ᵥ S j)) * (Cᵀ *ᵥ S j) a = 0) := by
        classical
        set w : Fin m → Fin n → ℝ := fun j => Cᵀ *ᵥ S j with hw
        set ν : Fin m → ℝ := fun j => √(w j ⬝ᵥ w j) with hν
        show ∃ α : Fin m → ℝ, (∀ j, 0 ≤ α j) ∧
          (∀ j, α j * (ν j + n * (S j ⬝ᵥ d) - n * t j) = 0) ∧
          (∀ a b, ∑ j, α j * (w j a * w j b) = if a = b then 1 else 0) ∧
          (∀ a, ∑ j, α j * ν j * w j a = 0)
        set J : Finset (Fin m) :=
          Finset.univ.filter (fun j => ν j + n * (S j ⬝ᵥ d) = n * t j ∧ 0 < ν j) with hJ
        set pt : Fin m → (Fin n → Fin n → ℝ) × (Fin n → ℝ) :=
          fun j => (fun a b => w j a * w j b / (ν j) ^ 2, fun a => w j a / ν j) with hpt
        set x0 : (Fin n → Fin n → ℝ) × (Fin n → ℝ) := (fun a b => if a = b then 1 / n else 0, 0)
          with hx0
        set Δ : Set (Fin m → ℝ) := {μ | (∀ j, 0 ≤ μ j) ∧ (∀ j, j ∉ J → μ j = 0) ∧ ∑ j, μ j = 1}
          with hΔ
        set L : (Fin m → ℝ) → (Fin n → Fin n → ℝ) × (Fin n → ℝ) := fun μ => ∑ j, μ j • pt j with hL
        by_cases hx0T : x0 ∈ L '' Δ
        · obtain ⟨μ, ⟨hμ0, hμJ, hμ1⟩, hx⟩ := hx0T
          refine ⟨fun j => n * μ j / (ν j) ^ 2, fun j => by have := hμ0 j; positivity, ?_, ?_, ?_⟩
          · intro j
            by_cases hj : j ∈ J
            · have := (Finset.mem_filter.1 hj).2.1
              simp [this]
            · simp [hμJ j hj]
          · intro a b
            have := congrArg (fun x : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => x.1 a b) hx
            simp only [hL, hpt, hx0, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul] at this
            have e : ∑ j, n * μ j / ν j ^ 2 * (w j a * w j b) =
                n * ∑ j, μ j * (w j a * w j b / ν j ^ 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [e, this]
            split_ifs <;> field_simp <;> simp
          · intro a
            have := congrArg (fun x : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => x.2 a) hx
            simp only [hL, hpt, hx0, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Pi.zero_apply] at this
            have e : ∑ j, n * μ j / ν j ^ 2 * ν j * w j a = n * ∑ j, μ j * (w j a / ν j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rcases eq_or_ne (ν j) 0 with h | h
              · simp [h]
              · field_simp
            rw [e, this, mul_zero]
        · exfalso
          have hΔconv : Convex ℝ Δ := by
            intro μ hμ μ' hμ' a b ha hb hab
            refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
            · have := hμ.1 j; have := hμ'.1 j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
            · simp [hμ.2.1 j hj, hμ'.2.1 j hj]
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, hμ.2.2, hμ'.2.2]
              linarith
          have hTconv : Convex ℝ (L '' Δ) := by
            rintro _ ⟨μ, hμ, rfl⟩ _ ⟨μ', hμ', rfl⟩ a b ha hb hab
            refine ⟨a • μ + b • μ', hΔconv hμ hμ' ha hb hab, ?_⟩
            simp only [hL, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
              Finset.sum_add_distrib, Finset.smul_sum]
          have hΔc : IsCompact Δ := by
            refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc
              (a := (0:ℝ)) (b := 1)) ?_ ?_
            · have h1 : IsClosed {μ : Fin m → ℝ | ∀ j, 0 ≤ μ j} := by
                simp only [Set.ofPred_forall]
                exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
              have h2 : IsClosed {μ : Fin m → ℝ | ∀ j, j ∉ J → μ j = 0} := by
                simp only [Set.ofPred_forall]
                exact isClosed_iInter fun j => isClosed_iInter fun _ =>
                  isClosed_eq (continuous_apply j) continuous_const
              have h3 : IsClosed {μ : Fin m → ℝ | ∑ j, μ j = 1} :=
                isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
              have : Δ = {μ : Fin m → ℝ | ∀ j, 0 ≤ μ j} ∩ ({μ : Fin m → ℝ | ∀ j, j ∉ J → μ j = 0} ∩
                {μ : Fin m → ℝ | ∑ j, μ j = 1}) := by ext; simp [hΔ]
              rw [this]; exact h1.inter (h2.inter h3)
            · intro μ hμ
              rw [Set.mem_univ_pi]
              intro j
              refine ⟨hμ.1 j, ?_⟩
              rw [← hμ.2.2]
              exact Finset.single_le_sum (fun i _ => hμ.1 i) (Finset.mem_univ j)
          have hLc : Continuous L := by
            simp only [hL]
            exact continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
          have hTcl : IsClosed (L '' Δ) := (hΔc.image hLc).isClosed
          obtain ⟨f, u, hfx0, hfT⟩ := geometric_hahn_banach_point_closed hTconv hTcl hx0T
          have hfpt : ∀ j ∈ J, u < f (pt j) := by
            intro j hj
            refine hfT _ ⟨Pi.single j 1, ⟨fun i => ?_, fun i hi => ?_, ?_⟩, ?_⟩
            · by_cases h : i = j
              · subst h; simp
              · simp [h]
            · have : i ≠ j := fun h => hi (h ▸ hj)
              simp [this]
            · simp
            · simp only [hL]
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hi; simp [hi]
              · simp
          have hww : ∀ j, 0 ≤ w j ⬝ᵥ w j := fun j =>
            Finset.sum_nonneg fun k _ => mul_self_nonneg _
          set Fm : Matrix (Fin n) (Fin n) ℝ :=
            Matrix.of fun a b => f ((Pi.single a (Pi.single b 1) : Fin n → Fin n → ℝ), 0) with hFm
          set hv : Fin n → ℝ := fun a => f (0, (Pi.single a 1 : Fin n → ℝ)) with hhv
          have hdec : ∀ x : (Fin n → Fin n → ℝ) × (Fin n → ℝ),
              f x = ∑ a, ∑ b, x.1 a b * Fm a b + ∑ a, x.2 a * hv a := by
            intro x
            have : x = ∑ a, ∑ b, x.1 a b • ((Pi.single a (Pi.single b 1) : Fin n → Fin n → ℝ),
                (0 : Fin n → ℝ)) + ∑ a, x.2 a • ((0 : Fin n → Fin n → ℝ), (Pi.single a 1 : Fin n → ℝ)) := by
              refine Prod.ext (funext fun a => funext fun b => ?_) (funext fun a => ?_)
              · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
              · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [this]
            rw [map_add, map_sum, map_sum]
            congr 1
            · refine Finset.sum_congr rfl fun a _ => ?_
              rw [map_sum]
              exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]; rfl
            · exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
          have hfx0' : f x0 = (∑ a, Fm a a) / n := by
            rw [hdec]; simp [hx0, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by ring
          have hfpt' : ∀ j, ν j ≠ 0 → (ν j) ^ 2 * f (pt j) =
              ∑ a, ∑ b, w j a * w j b * Fm a b + ν j * ∑ a, w j a * hv a := by
            intro j hj
            rw [hdec]; simp only [hpt]
            rw [mul_add]
            congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
              field_simp
            · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              field_simp; try ring
          set G : Matrix (Fin n) (Fin n) ℝ := u • 1 - Fm with hG
          set δ : Fin n → ℝ := -(1 / (n:ℝ)) • hv with hδ
          have htrG : 0 < trace G := by
            have : trace G = n * u - ∑ a, Fm a a := by
              simp [hG, trace, Matrix.sub_apply, Finset.sum_sub_distrib, one_apply]
            rw [this]
            rw [hfx0', div_lt_iff₀ hnR] at hfx0; linarith
          set X : Fin m → ℝ := fun j => w j ⬝ᵥ w j with hX
          set aa : Fin m → ℝ := fun j => w j ⬝ᵥ (Gᵀ *ᵥ w j) with haa
          set q : Fin m → ℝ := fun j => (Gᵀ *ᵥ w j) ⬝ᵥ (Gᵀ *ᵥ w j) with hq
          set β : Fin m → ℝ := fun j => w j ⬝ᵥ hv with hβ
          set g : Fin m → ℝ → ℝ := fun j ε =>
            √(X j + 2 * ε * aa j + ε ^ 2 * q j) + n * (S j ⬝ᵥ d) - ε * β j with hg
          have hgcont : ∀ j, Continuous (g j) := by
            intro j
            simp only [hg]
            fun_prop
          have haaF : ∀ j, aa j = u * X j - ∑ a, ∑ b, w j a * w j b * Fm a b := by
            intro j
            simp only [haa, hX]
            rw [hG, transpose_sub, transpose_smul, transpose_one, sub_mulVec, smul_mulVec, one_mulVec,
              dotProduct_sub, dotProduct_smul, smul_eq_mul]
            congr 1
            simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          have hev : ∀ j, ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), g j ε ≤ n * t j := by
            intro j
            by_cases hj : j ∈ J
            · obtain ⟨hact, hνpos⟩ := (Finset.mem_filter.1 hj).2
              have hXν : ν j ^ 2 = X j := Real.sq_sqrt (hww j)
              have hneg : aa j - ν j * β j < 0 := by
                have h1 := hfpt j hj
                have h2 := hfpt' j hνpos.ne'
                have h3 := haaF j
                have : aa j - ν j * β j = ν j ^ 2 * (u - f (pt j)) := by
                  rw [mul_sub, h2, h3, hXν]; simp only [hβ, dotProduct]; ring
                rw [this]
                exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
              have t1 : Filter.Tendsto (fun ε : ℝ => ν j + ε * β j) (nhds 0) (nhds (ν j)) := by
                exact ((continuous_const.add (continuous_id.mul continuous_const)) :
                  Continuous fun ε : ℝ => ν j + ε * β j).tendsto' 0 _ (by simp [hν])
              have t2 : Filter.Tendsto (fun ε : ℝ => 2 * (aa j - ν j * β j) + ε * (q j - β j ^ 2))
                  (nhds 0) (nhds (2 * (aa j - ν j * β j))) := by
                exact ((continuous_const.add (continuous_id.mul continuous_const)) :
                  Continuous fun ε : ℝ => 2 * (aa j - ν j * β j) + ε * (q j - β j ^ 2)).tendsto' 0 _
                    (by simp)
              have e1 := t1.eventually (lt_mem_nhds hνpos)
              have e2 := t2.eventually (gt_mem_nhds (by linarith : 2 * (aa j - ν j * β j) < 0))
              filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin]
                with ε h1 h2 h3
              have h3' : (0:ℝ) < ε := h3
              have hsq : √(X j + 2 * ε * aa j + ε ^ 2 * q j) ≤ ν j + ε * β j := by
                calc √(X j + 2 * ε * aa j + ε ^ 2 * q j) ≤ √((ν j + ε * β j) ^ 2) := by
                      apply Real.sqrt_le_sqrt
                      have := mul_lt_mul_of_pos_left h2 h3'
                      nlinarith
                  _ = ν j + ε * β j := Real.sqrt_sq h1.le
              simp only [hg]
              linarith
            · by_cases hstrict : ν j + n * (S j ⬝ᵥ d) < n * t j
              · have h0 : g j 0 = ν j + n * (S j ⬝ᵥ d) := by simp [hg, hX, hν]
                have := (hgcont j).tendsto 0
                filter_upwards [nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (h0 ▸ hstrict)))]
                  with ε h
                exact h.le
              · have hFej : ν j + n * (S j ⬝ᵥ d) ≤ n * t j := hFe j
                have heq : ν j + n * (S j ⬝ᵥ d) = n * t j := by linarith
                have hν0 : ν j = 0 := by
                  have : ¬ (0 < ν j) := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq, h⟩)
                  exact le_antisymm (not_lt.1 this) (Real.sqrt_nonneg _)
                have hX0 : X j = 0 := by
                  have := Real.sqrt_eq_zero'.1 hν0
                  exact le_antisymm this (hww j)
                have hw0 : w j = 0 := by
                  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (w j k))).1 hX0
                  funext k
                  exact mul_self_eq_zero.1 (this k (Finset.mem_univ k))
                refine Filter.Eventually.of_forall fun ε => ?_
                have : g j ε = n * (S j ⬝ᵥ d) := by
                  simp [hg, hX, haa, hq, hβ, hw0]
                rw [this]; linarith
          have hdetev : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 1 < det (1 + ε • G) := by
            set P := (det (1 + (Polynomial.X : Polynomial ℝ) • G.map Polynomial.C)).divX.divX
            have t3 : Filter.Tendsto (fun ε => trace G + ε * P.eval ε) (nhds 0) (nhds (trace G)) := by
              have : Continuous fun ε => trace G + ε * P.eval ε :=
                continuous_const.add (continuous_id.mul P.continuous)
              simpa using this.tendsto 0
            filter_upwards [nhdsWithin_le_nhds (t3.eventually (lt_mem_nhds htrG)), self_mem_nhdsWithin]
              with ε h1 h2
            have h2' : (0:ℝ) < ε := h2
            rw [det_one_add_smul]
            have : 0 < ε * (trace G + ε * P.eval ε) := mul_pos h2' h1
            nlinarith
          obtain ⟨ε, hεall, hεdet, hεpos⟩ :=
            ((Filter.eventually_all.2 hev).and (hdetev.and self_mem_nhdsWithin)).exists
          have hfeas : ∀ j, √(((C * (1 + ε • G))ᵀ *ᵥ S j) ⬝ᵥ ((C * (1 + ε • G))ᵀ *ᵥ S j))
              + n * (S j ⬝ᵥ (d + ε • (C *ᵥ δ))) ≤ n * t j := by
            intro j
            have hv1 : (C * (1 + ε • G))ᵀ *ᵥ S j = w j + ε • (Gᵀ *ᵥ w j) := by
              rw [transpose_mul, ← mulVec_mulVec, transpose_add, transpose_one, transpose_smul,
                add_mulVec, one_mulVec, smul_mulVec]
            have hv2 : (w j + ε • (Gᵀ *ᵥ w j)) ⬝ᵥ (w j + ε • (Gᵀ *ᵥ w j))
                = X j + 2 * ε * aa j + ε ^ 2 * q j := by
              simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
              rw [dotProduct_comm (Gᵀ *ᵥ w j) (w j)]
              simp only [hX, haa, hq]
              ring
            have hv3 : n * (S j ⬝ᵥ (d + ε • (C *ᵥ δ))) = n * (S j ⬝ᵥ d) - ε * β j := by
              have : S j ⬝ᵥ (C *ᵥ δ) = w j ⬝ᵥ δ := by
                simp only [hw]; rw [hsw, transpose_transpose]
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul, this, hδ, dotProduct_smul,
                smul_eq_mul]
              simp only [hβ]
              field_simp
              ring
            rw [hv1, hv2, hv3]
            have := hεall j
            simp only [hg] at this
            linarith
          have := hopt _ _ hfeas
          rw [det_mul] at this
          have := lt_mul_of_one_lt_right hdet hεdet
          linarith
      obtain ⟨α, hα0, hslack, hI, hZ⟩ := john
      -- square root
      have sqrtB : ∃ B : Matrix (Fin n) (Fin n) ℝ, B.PosDef ∧ B * B = C * Cᵀ ∧ B.det = C.det := by
        have hM : (C * Cᵀ).PosSemidef := by
          have := posSemidef_self_mul_conjTranspose C
          simpa using this
        have h2 : (CFC.sqrt (C * Cᵀ)).det = C.det := by
          rw [hM.det_sqrt, det_mul, det_transpose, RCLike.sqrt_real, Real.sqrt_mul_self hdet.le]
        refine ⟨CFC.sqrt (C * Cᵀ), ?_, ?_, h2⟩
        · have h1 : (CFC.sqrt (C * Cᵀ)).PosSemidef := (CFC.sqrt_nonneg (C * Cᵀ)).posSemidef
          exact h1.posDef_iff_det_ne_zero.mpr (by rw [h2]; exact hdet.ne')
        · exact CFC.sqrt_mul_sqrt_self (C * Cᵀ) hM.nonneg
      obtain ⟨B, hBpd, hBB, hBdet⟩ := sqrtB
      have hsmvie : ((Real.log B.det : ℝ) : EReal) ≤ logVolSmvie S t := by
        unfold logVolSmvie
        refine le_iSup_of_le B (le_iSup_of_le d (le_iSup_of_le ⟨hBpd, ?_⟩ le_rfl))
        intro j
        have hBT : Bᵀ = B := by simpa [conjTranspose_eq_transpose_of_trivial] using hBpd.isHermitian.eq
        have : (B *ᵥ S j) ⬝ᵥ (B *ᵥ S j) = (Cᵀ *ᵥ S j) ⬝ᵥ (Cᵀ *ᵥ S j) := by
          rw [hsw, hsw, hBT, transpose_transpose, mulVec_mulVec, mulVec_mulVec, hBB]
        rw [this]; exact hFe j
      have hsdp : logVolSdp S t ≤ ((-Real.log (B⁻¹).det : ℝ) : EReal) := by
        set A := B⁻¹ with hAdef
        have hApd : A.PosDef := hBpd.inv
        have hAT : Aᵀ = A := by
          simpa [conjTranspose_eq_transpose_of_trivial] using hApd.isHermitian.eq
        have hCu : IsUnit C.det := hdet.ne'.isUnit
        set b : Fin n → ℝ := -(A *ᵥ d) with hb
        set w : Fin m → Fin n → ℝ := fun j => Cᵀ *ᵥ S j with hw
        set ν : Fin m → ℝ := fun j => √(w j ⬝ᵥ w j) with hν
        set κ : Fin m → ℝ := fun j => α j * ν j with hκ
        set N : Matrix (Fin m) (Fin m) ℝ :=
          Matrix.of fun i j => κ i * κ j - α i * α j * (w i ⬝ᵥ w j) with hN
        replace hI : ∀ a b, ∑ j, α j * (w j a * w j b) = if a = b then 1 else 0 := hI
        replace hZ : ∀ a, ∑ j, α j * ν j * w j a = 0 := hZ
        replace hslack : ∀ j, α j * (ν j + n * (S j ⬝ᵥ d) - n * t j) = 0 := hslack
        have hww : ∀ j, 0 ≤ w j ⬝ᵥ w j := fun j =>
          Finset.sum_nonneg fun k _ => mul_self_nonneg _
        have hνsq : ∀ j, ν j * ν j = w j ⬝ᵥ w j := fun j => Real.mul_self_sqrt (hww j)
        -- basic facts
        have F1 : ∀ y j, S j ⬝ᵥ (C *ᵥ y) = w j ⬝ᵥ y := by
          intro y j
          simp only [hw]
          rw [hsw, transpose_transpose]
        have F2 : ∀ y a, ∑ j, α j * (w j ⬝ᵥ y) * w j a = y a := by
          intro y a
          have : ∀ j, α j * (w j ⬝ᵥ y) * w j a = ∑ c, y c * (α j * (w j a * w j c)) := by
            intro j; simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
          simp only [this]
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, hI]
          simp
        have F3 : ∀ y, ∑ j, κ j * (w j ⬝ᵥ y) = 0 := by
          intro y
          have : ∀ j, κ j * (w j ⬝ᵥ y) = ∑ c, y c * (α j * ν j * w j c) := by
            intro j; simp only [hκ, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
          simp only [this]
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum]
          simp [hZ]
        have F4 : ∑ j, α j * (w j ⬝ᵥ w j) = n := by
          have : ∀ j, α j * (w j ⬝ᵥ w j) = ∑ c, α j * (w j c * w j c) := by
            intro j; simp only [dotProduct, Finset.mul_sum]
          simp only [this]
          rw [Finset.sum_comm]
          simp [hI]
        have F5 : ∀ j, (n:ℝ) * (α j * (t j - S j ⬝ᵥ d)) = α j * ν j := by
          intro j
          have := hslack j
          linarith
        have hd : ∀ j, S j ⬝ᵥ d = w j ⬝ᵥ (C⁻¹ *ᵥ d) := by
          intro j; rw [← F1, mulVec_mulVec, mul_nonsing_inv _ hCu, one_mulVec]
        have F6 : ∑ j, κ j * t j = 1 := by
          have : ∀ j, κ j * t j = κ j * (w j ⬝ᵥ (C⁻¹ *ᵥ d)) + α j * (w j ⬝ᵥ w j) / n := by
            intro j
            have h5 := F5 j
            rw [← hνsq, ← hd]
            simp only [hκ]
            field_simp
            linear_combination (ν j) * h5
          simp only [this, Finset.sum_add_distrib, F3, ← Finset.sum_div, F4]
          field_simp
          simp
        have F7 : ∀ a, ∑ j, α j * t j * w j a = (C⁻¹ *ᵥ d) a := by
          intro a
          have : ∀ j, α j * t j * w j a = α j * (w j ⬝ᵥ (C⁻¹ *ᵥ d)) * w j a + (α j * ν j * w j a) / n := by
            intro j
            have h5 := F5 j
            rw [← hd]
            field_simp
            linear_combination (w j a) * h5
          simp only [this, Finset.sum_add_distrib, F2, ← Finset.sum_div, hZ]
          simp
        have hCS : ∀ i j, w i ⬝ᵥ w j ≤ ν i * ν j := by
          intro i j
          simp only [hν]
          rw [← Real.sqrt_mul (hww i)]
          refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
          have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w i) (w j)
          simpa [dotProduct, sq] using this
        have hAs : ∀ i k, A k i = A i k := fun i k => by
          rw [← transpose_apply A i k, hAT]
        unfold logVolSdp
        refine iInf_le_of_le A (iInf_le_of_le b (iInf_le_of_le N (iInf_le_of_le (A * A)
          (iInf_le_of_le (A *ᵥ b) (iInf_le_of_le (b ⬝ᵥ b) (iInf_le_of_le ⟨hApd, ?_⟩ le_rfl))))))
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i j
          simp only [hN, of_apply, hκ]
          have := hCS i j
          have h0 : 0 ≤ α i * α j := mul_nonneg (hα0 i) (hα0 j)
          nlinarith
        · show (A * A)ᵀ = A * A
          rw [transpose_mul, hAT]
        · rw [posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun x => ?_⟩
          · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
            have hNT : Nᵀ = N := by
              ext i j; simp only [hN, transpose_apply, of_apply]; rw [dotProduct_comm]; ring
            have hFT : (A * A)ᵀ = A * A := by rw [transpose_mul, hAT]
            simp only [transpose_sub, transpose_neg, transpose_mul, transpose_transpose, hNT,
              Matrix.mul_assoc, MinVolEllipsoid.borderedMatrix, fromBlocks_transpose,
              transpose_replicateCol, transpose_replicateRow, hFT]
            congr 2
          · rw [star_trivial]
            set xs : Fin n → ℝ := fun i => x (Sum.inl i) with hxs
            set τ : ℝ := x (Sum.inr ()) with hτ
            set W : Matrix (Fin m) (Fin n) ℝ := of fun i a => α i * w i a with hW
            have hNW : N = vecMulVec κ κ - W * Wᵀ := by
              ext i j
              simp only [hN, hW, of_apply, Matrix.sub_apply, vecMulVec_apply, mul_apply, transpose_apply,
                dotProduct, Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun a _ => by ring
            have hz : calS S t *ᵥ x = fun j => t j * τ - w j ⬝ᵥ (C⁻¹ *ᵥ xs) := by
              ext j
              rw [← F1, mulVec_mulVec, mul_nonsing_inv _ hCu, one_mulVec]
              simp [calS, mulVec, dotProduct, Fintype.sum_sum_type, xs, τ]
              ring
            have hq1 : x ⬝ᵥ (((calS S t)ᵀ * N * calS S t) *ᵥ x)
                = (calS S t *ᵥ x) ⬝ᵥ (N *ᵥ (calS S t *ᵥ x)) := by
              rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm x,
                ← dotProduct_mulVec, dotProduct_comm]
            have hNq : ∀ z : Fin m → ℝ, z ⬝ᵥ (N *ᵥ z) = (κ ⬝ᵥ z) * (κ ⬝ᵥ z)
                - (Wᵀ *ᵥ z) ⬝ᵥ (Wᵀ *ᵥ z) := by
              intro z
              rw [hNW, sub_mulVec, dotProduct_sub, vecMulVec_mulVec, dotProduct_smul]
              simp only [op_smul_eq_smul, smul_eq_mul]
              rw [dotProduct_comm z κ, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
            have hWz : Wᵀ *ᵥ (calS S t *ᵥ x) = C⁻¹ *ᵥ (τ • d - xs) := by
              rw [hz, mulVec_sub, mulVec_smul]
              ext a
              simp only [mulVec, dotProduct, transpose_apply, hW, of_apply, Pi.sub_apply,
                Pi.smul_apply, smul_eq_mul]
              have h7 := F7 a
              have h2 := F2 (C⁻¹ *ᵥ xs) a
              simp only [mulVec, dotProduct] at h7 h2
              rw [← h7, ← h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            have hκz : κ ⬝ᵥ (calS S t *ᵥ x) = τ := by
              rw [hz]
              simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
              have h3 := F3 (C⁻¹ *ᵥ xs)
              simp only [dotProduct] at h3 F6
              rw [h3]
              rw [show ∑ i, κ i * (t i * τ) = (∑ i, κ i * t i) * τ by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring, F6]
              ring
            have hbord : x ⬝ᵥ (MinVolEllipsoid.borderedMatrix (A * A) (A *ᵥ b) (A *ᵥ b) (b ⬝ᵥ b - 1)
                *ᵥ x) = xs ⬝ᵥ ((A * A) *ᵥ xs) + 2 * τ * ((A *ᵥ b) ⬝ᵥ xs) + τ * τ * (b ⬝ᵥ b - 1) := by
              simp [MinVolEllipsoid.borderedMatrix, dotProduct, mulVec, Fintype.sum_sum_type,
                fromBlocks, xs, τ, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
              have e : ∀ i, 2 * x (Sum.inr ()) * ((∑ x, A i x * b x) * x (Sum.inl i)) =
                  x (Sum.inr ()) * ((∑ x, A i x * b x) * x (Sum.inl i)) +
                    x (Sum.inl i) * ((∑ x, A i x * b x) * x (Sum.inr ())) := fun i => by ring
              simp only [e, Finset.sum_add_distrib]; ring
            have G : ∀ u, (C⁻¹ *ᵥ u) ⬝ᵥ (C⁻¹ *ᵥ u) = (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
              intro u
              rw [hsw, hsw A, mulVec_mulVec, mulVec_mulVec, hAT, transpose_nonsing_inv,
                ← Matrix.mul_inv_rev, ← hBB, hAdef, Matrix.mul_inv_rev]
            have e1 : xs ⬝ᵥ ((A * A) *ᵥ xs) = (A *ᵥ xs) ⬝ᵥ (A *ᵥ xs) := by
              rw [hsw A, hAT, mulVec_mulVec]
            have e2 : (A *ᵥ b) ⬝ᵥ xs = -((A *ᵥ d) ⬝ᵥ (A *ᵥ xs)) := by
              rw [hb, mulVec_neg, neg_dotProduct, hsw A, hAT]
            have e3 : b ⬝ᵥ b = (A *ᵥ d) ⬝ᵥ (A *ᵥ d) := by
              rw [hb, neg_dotProduct, dotProduct_neg, neg_neg]
            have e4 : (A *ᵥ (τ • d - xs)) ⬝ᵥ (A *ᵥ (τ • d - xs)) = τ * τ * ((A *ᵥ d) ⬝ᵥ (A *ᵥ d))
                - 2 * τ * ((A *ᵥ d) ⬝ᵥ (A *ᵥ xs)) + (A *ᵥ xs) ⬝ᵥ (A *ᵥ xs) := by
              rw [mulVec_sub, mulVec_smul]
              simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
              rw [dotProduct_comm (A *ᵥ xs) (A *ᵥ d)]
              ring
            rw [sub_mulVec, neg_mulVec, dotProduct_sub, dotProduct_neg, hq1, hNq, hWz, hκz, hbord,
              G, e4, e1, e2, e3]
            apply le_of_eq
            ring
        · set Mx : Matrix (Fin n) ((Fin n ⊕ Unit) ⊕ Fin n) ℝ := of fun k c =>
            Sum.elim (Sum.elim (fun i => A k i) (fun _ => b k)) (fun i => (1 : Matrix (Fin n) (Fin n) ℝ) k i) c
            with hMx
          have : MinVolEllipsoid.ineq3Right A b (A * A) (A *ᵥ b) (b ⬝ᵥ b) = Mxᴴ * Mx := by
            ext p q
            rcases p with ((i | u) | i) <;> rcases q with ((j | v) | j) <;>
              simp [MinVolEllipsoid.ineq3Right, MinVolEllipsoid.borderedMatrix, MinVolEllipsoid.stackAb,
                Mx, mul_apply, mulVec, dotProduct, one_apply, hAs]
            all_goals first
              | exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
              | exact if_congr eq_comm rfl rfl
          rw [this]; exact posSemidef_conjTranspose_mul_self Mx
      have : -Real.log (B⁻¹).det = Real.log B.det := by
        rw [det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, neg_neg]
      rw [this] at hsdp
      exact hsdp.trans hsmvie
