-- Prove2me | solution 1 for GlobalTheory.T.runWeight_dominant_and_gaps_definiteCase
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:32:38.646673+00:00
-- url     : https://prove2.me/submissions/cdee260f-9993-484a-b294-cc681aa397e1

import Mathlib
import Definitions.hex_b9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_RunWeightDominantAndGapsDefiniteCase
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_1a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_RunWeightDominantAndGapsDefiniteCaseStatement
import Theorems.hex_2a.hex_cd.Thm_GlobalTheory_RunWeightDom_fdiv_spec
import Theorems.hex_6f.hex_5d.Thm_GlobalTheory_RunWeightDom_le_of_succ_lt
import Theorems.hex_8a.hex_a4.Thm_GlobalTheory_RunWeightDom_lt_of_succ_lt
import Theorems.hex_ae.hex_a5.Thm_GlobalTheory_Shares_WtDic_weights_dictionary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.RunWeightDom
theorem block {p : ℕ} (hp : 0 < p) (ka wL wF : Fin p → ℕ) (T Dm r c : ℤ) (hD : 0 ≤ Dm) (hr : 0 ≤ r)
    (h40 : 40 * (Dm + 2) ≤ T) (hc : c ≤ T)
    (hg : ∀ i : Fin p, i.1 + 1 < p → (T + Dm + 2) * (T + Dm + 2 + 2 * r) ≤ gapZ ka i + 2)
    (hl : ∀ i : Fin p, i.1 + 1 = p → 2 * T ^ 2 ≤ ka i)
    (hL : ∀ i : Fin p, gapZ wL i = if i.1 + 1 < p then Int.fdiv (gapZ ka i + 2) (T + Dm + 2)
      else Int.fdiv ((ka i : ℤ) - c) (T + Dm + 2))
    (hF : ∀ i, (wF i : ℤ) = ka i - T * wL i) :
    (∀ i, i + 1 < p → (ext0 wL (i + 1) : ℤ) < ext0 wL i) ∧
    (∀ i, i + 1 < p → (ext0 wF (i + 1) : ℤ) - 2 + (Dm + 2) * (ext0 wL i - ext0 wL (i + 1)) ≤ ext0 wF i) ∧
    19 * T ≤ 10 * (ext0 wL (p - 1) : ℤ) ∧ (Dm + 2) * (ext0 wL (p - 1) : ℤ) + c ≤ ext0 wF (p - 1) := by
  have hT' : 0 < T + Dm + 2 := by linarith
  have e : ∀ (f : Fin p → ℕ) (i : ℕ) (hi : i < p), ext0 f i = f ⟨i, hi⟩ := by
    intro f i hi
    simp [ext0, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [e wL (i + 1) hi, e wL i (by omega)]
    have hg' := hg ⟨i, by omega⟩ hi
    have hL' := hL ⟨i, by omega⟩
    simp only [gapZ, hi, dif_pos, if_true] at hL' hg'
    obtain ⟨ρ, hρ0, hρ1, hx⟩ := fdiv_spec hT' hL'
    nlinarith
  · intro i hi
    rw [e wF (i + 1) hi, e wF i (by omega), e wL (i + 1) hi, e wL i (by omega),
      hF ⟨i + 1, hi⟩, hF ⟨i, by omega⟩]
    have hL' := hL ⟨i, by omega⟩
    simp only [gapZ, hi, dif_pos, if_true] at hL'
    obtain ⟨ρ, hρ0, hρ1, hx⟩ := fdiv_spec hT' hL'
    linarith
  · have hlast : p - 1 < p := by omega
    rw [e wL (p - 1) hlast]
    have hl' := hl ⟨p - 1, hlast⟩ (by simp; omega)
    have hL' := hL ⟨p - 1, hlast⟩
    have hn : ¬ (p - 1 + 1 < p) := by omega
    simp only [gapZ, hn, dif_neg, if_false, not_false_eq_true] at hL'
    obtain ⟨ρ, hρ0, hρ1, hx⟩ := fdiv_spec hT' hL'
    by_contra hc'
    have h1 : 10 * (wL ⟨p - 1, hlast⟩ : ℤ) ≤ 19 * T - 1 := by linarith [not_le.mp hc']
    nlinarith [mul_le_mul_of_nonneg_left h1 hT'.le, mul_nonneg (by linarith : (0 : ℤ) ≤ 41 * T - 40 * (T + Dm + 2)) (by linarith : (0 : ℤ) ≤ 19 * T + 9)]
  · have hlast : p - 1 < p := by omega
    rw [e wL (p - 1) hlast, e wF (p - 1) hlast, hF ⟨p - 1, hlast⟩]
    have hL' := hL ⟨p - 1, hlast⟩
    have hn : ¬ (p - 1 + 1 < p) := by omega
    simp only [gapZ, hn, dif_neg, if_false, not_false_eq_true] at hL'
    obtain ⟨ρ, hρ0, hρ1, hx⟩ := fdiv_spec hT' hL'
    nlinarith
end GlobalTheory.RunWeightDom
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.RunWeightDom
theorem row {r p q : ℕ} (hpq : p + q = r) (T Dm nL nF : ℤ) (hnL : 0 ≤ nL) (hnF : 0 ≤ nF)
    (LP LM FP FM : ℕ → ℤ) (L F : Fin r → ℤ) (hT : 0 ≤ T)
    (hL : ∀ a : Fin r, L a = if q ≤ (a : ℕ) then LP (a - q) + nL else -LM (q - 1 - a) - nL)
    (hF : ∀ a : Fin r, F a = if q ≤ (a : ℕ) then FP (a - q) + nF else -FM (q - 1 - a) - nF)
    (p1 : ∀ i, i + 1 < p → LP (i + 1) < LP i)
    (p2 : ∀ i, i + 1 < p → FP (i + 1) - 2 + (Dm + 2) * (LP i - LP (i + 1)) ≤ FP i)
    (p3 : 19 * T ≤ 10 * LP (p - 1)) (p4 : (Dm + 2) * LP (p - 1) + ((Dm + 2) * (2 * nL) + 2 * r) ≤ FP (p - 1))
    (m1 : ∀ i, i + 1 < q → LM (i + 1) < LM i)
    (m2 : ∀ i, i + 1 < q → FM (i + 1) - 2 + (Dm + 2) * (LM i - LM (i + 1)) ≤ FM i)
    (m3 : 19 * T ≤ 10 * LM (q - 1)) (m4 : (Dm + 2) * LM (q - 1) + 0 ≤ FM (q - 1)) :
    (∀ i j : Fin r, i < j → (j : ℕ) < q → L j < L i) ∧
    (∀ i j : Fin r, q ≤ (i : ℕ) → i < j → L j < L i) ∧
    (∀ a b : Fin r, (b : ℕ) = a + 1 → (b : ℕ) ≠ q →
      F b - (2 * (b : ℤ) - ((r : ℤ) - 1)) - Dm * L b + 2 * (L a - L b) ≤
        F a - (2 * (a : ℤ) - ((r : ℤ) - 1)) - Dm * L a) ∧
    (∀ a b : Fin r, (a : ℕ) < q → q ≤ (b : ℕ) → 19 * T ≤ 10 * (L b - L a)) ∧
    (∀ a b : Fin r, (a : ℕ) = 0 → (b : ℕ) = r - 1 → 0 < p → 0 < q →
      2 * (L b - L a) ≤ F b - (2 * (b : ℤ) - ((r : ℤ) - 1)) - Dm * L b -
        (F a - (2 * (a : ℤ) - ((r : ℤ) - 1)) - Dm * L a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hjq
    have hij' : (i : ℕ) < j := hij
    have hi' : ¬ q ≤ (i : ℕ) := by omega
    have hj' : ¬ q ≤ (j : ℕ) := by omega
    rw [hL i, hL j, if_neg hi', if_neg hj']
    have key := lt_of_succ_lt m1 (q - 1 - j) (q - 1 - i) (by omega) (by omega)
    linarith
  · intro i j hqi hij
    have hij' : (i : ℕ) < j := hij
    have hj' : q ≤ (j : ℕ) := by omega
    have hjr := j.isLt
    rw [hL i, hL j, if_pos hqi, if_pos hj']
    have key := lt_of_succ_lt p1 (i - q) (j - q) (by omega) (by omega)
    linarith
  · intro a b hb hbq
    have hbr := b.isLt
    have hbz : ((b : ℕ) : ℤ) = ((a : ℕ) : ℤ) + 1 := by rw [hb]; push_cast; ring
    by_cases ha : q ≤ (a : ℕ)
    · have hb' : q ≤ (b : ℕ) := by omega
      rw [hL a, hL b, hF a, hF b, if_pos ha, if_pos ha, if_pos hb', if_pos hb']
      have hi : (b : ℕ) - q = (a : ℕ) - q + 1 := by omega
      rw [hi]
      have key := p2 ((a : ℕ) - q) (by omega)
      rw [hbz]
      linarith
    · have hb' : ¬ q ≤ (b : ℕ) := by omega
      rw [hL a, hL b, hF a, hF b, if_neg ha, if_neg ha, if_neg hb', if_neg hb']
      have hi : q - 1 - (a : ℕ) = q - 1 - (b : ℕ) + 1 := by omega
      rw [hi]
      have key := m2 (q - 1 - (b : ℕ)) (by omega)
      rw [hbz]
      linarith
  · intro a b ha hb
    have hbr := b.isLt
    have ha' : ¬ q ≤ (a : ℕ) := by omega
    rw [hL a, hL b, if_neg ha', if_pos hb]
    have h1 := le_of_succ_lt p1 ((b : ℕ) - q) (by omega)
    have h2 := le_of_succ_lt m1 (q - 1 - (a : ℕ)) (by omega)
    linarith
  · intro a b ha hb hp hq
    have ha' : ¬ q ≤ (a : ℕ) := by omega
    have hb' : q ≤ (b : ℕ) := by omega
    rw [hL a, hL b, hF a, hF b, if_neg ha', if_neg ha', if_pos hb', if_pos hb']
    have e1 : q - 1 - (a : ℕ) = q - 1 := by omega
    have e2 : (b : ℕ) - q = p - 1 := by omega
    have e3 : ((b : ℕ) : ℤ) = (r : ℤ) - 1 := by
      rw [hb]; have : 1 ≤ r := by omega
      push_cast [this]; ring
    have e4 : ((a : ℕ) : ℤ) = 0 := by rw [ha]; rfl
    rw [e1, e2, e3, e4]
    linarith
end GlobalTheory.RunWeightDom
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.RunWeightDomDef
open GlobalTheory.RunWeightDom
theorem run_weight_dom_definite : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CR CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ), FamilyHypotheses.HypPage large₂ (recPJ h j hj) H C2 A2 CR CT ka wL wF Tn nP nW h0 → j = D.R.m → 8 ≤ D.R.r → ∀ k : (T.U j T.σ₀).Comp, ((T.U j T.σ₀).X k).p0 = 0 ∧ IsStrictDom ((T.U j T.σ₀).X k) (laR T j wL k) ∧ ∀ (τ : ((T.U j T.σ₀).X k).Ψ) (a b : Fin D.R.r), (b : ℕ) = a + 1 → (laR T j wF k - kapW ((T.U j T.σ₀).X k) - WeightFamilies.dimY D j • laR T j wL k) τ b + 2 * (laR T j wL k τ a - laR T j wL k τ b) ≤ (laR T j wF k - kapW ((T.U j T.σ₀).X k) - WeightFamilies.dimY D j • laR T j wL k) τ a := by
  intro D T h j hj large₂ H C2 A2 CR CT ka wL wF Tn nP nW h0 hP hjm _ k
  obtain ⟨-, hS, -, -, -⟩ := hP
  obtain ⟨-, g1, g2, h4, -, h6, h7, -, -, -, -, -, -, -, hL, hF, -, -, -, h40, h21, -⟩ := hS
  obtain ⟨-, -, -, -, -, hp0, -, tt, hla⟩ := GlobalTheory.Shares.WtDic.weights_dictionary D T h j hj k
  have hk := D.R.m_add_three_le_k
  have hj1 := hj.1
  have hp : 0 < (D.R.sigW j).1 := by show 0 < D.R.k + j - 1; omega
  have hq : (D.R.sigW j).2 = 0 := by show D.R.m - j = 0; omega
  have hpq : (D.R.sigW j).1 + 0 = D.R.r := by
    show D.R.k + j - 1 + 0 = D.R.k + D.R.m - 1; omega
  have hz : ((T.U j T.σ₀).X k).p0 = 0 := hp0.trans hq
  have hTp : ((Tp D j Tn : ℕ) : ℤ) = (Tn : ℤ) + (WeightFamilies.dimY D j : ℤ) + 2 := by unfold Tp; push_cast; ring
  have h40' : 40 * ((WeightFamilies.dimY D j : ℤ) + 2) ≤ Tn := by exact_mod_cast h40
  have h21' : ((WeightFamilies.dimY D j : ℤ) + 2) * nW + 2 * D.R.r ≤ Tn := by exact_mod_cast h21
  have hn : (nW : ℤ) = 2 * ((wL.n / 2 : ℕ) : ℤ) := by
    have := hL.1
    obtain ⟨c, hc⟩ := wL.n_even
    omega
  have key := fun τ : ((T.U j T.σ₀).X k).Ψ => by
    have bP := block hp (ka.aP (tt τ)) (wL.aP (tt τ)) (wF.aP (tt τ)) Tn (WeightFamilies.dimY D j) D.R.r
      (((WeightFamilies.dimY D j : ℤ) + 2) * nW + 2 * D.R.r) (Int.natCast_nonneg _) (Int.natCast_nonneg _) h40' h21'
      (fun i hi => by have := g1 (tt τ) i hi; push_cast at this; rwa [hTp] at this)
      (fun i hi => by
        have h1 : 2 * (Tn : ℝ) ^ 2 ≤ (ka.aP (tt τ) i : ℝ) := by have := h6 (tt τ) i hi; linarith
        exact_mod_cast h1)
      (fun i => by have := hL.2.1 (tt τ) i; rwa [hTp, sub_sub] at this) (hF.2.1 (tt τ))
    rw [hn] at bP
    exact row hpq Tn (WeightFamilies.dimY D j) ((wL.n / 2 : ℕ) : ℤ) ((wF.n / 2 : ℕ) : ℤ) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) _ (fun _ => 2 * (Tn : ℤ)) _ (fun _ => ((WeightFamilies.dimY D j : ℤ) + 2) * (2 * (Tn : ℤ)))
      (laR T j wL k τ) (laR T j wF k τ) (Int.natCast_nonneg _)
      (fun a => by rw [hla, hz, if_pos (Nat.zero_le _), if_pos (Nat.zero_le _)])
      (fun a => by rw [hla, hz, if_pos (Nat.zero_le _), if_pos (Nat.zero_le _)])
      bP.1 bP.2.1 bP.2.2.1 bP.2.2.2
      (fun i hi => absurd hi (by omega)) (fun i hi => absurd hi (by omega)) (by omega) (by simp)
  refine ⟨hz, fun τ => ?_, fun τ a b hab => ?_⟩
  · obtain ⟨-, k2, -, -, -⟩ := key τ
    exact ⟨fun a b _ hb => absurd hb (by omega), fun a b _ hab => k2 a b (Nat.zero_le _) hab,
      fun a b ha _ => absurd ha (by omega)⟩
  · obtain ⟨-, -, k3, -, -⟩ := key τ
    simp only [Pi.sub_apply, nsmul_eq_mul, ReciprocityTheory.ChartRestriction.G.AR.Inst.kapW]
    exact k3 a b hab (by omega)
end GlobalTheory.RunWeightDomDef
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CR CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ), FamilyHypotheses.HypPage large₂ (recPJ h j hj) H C2 A2 CR CT ka wL wF Tn nP nW h0 → j = D.R.m → 8 ≤ D.R.r → ∀ k : (T.U j T.σ₀).Comp, ((T.U j T.σ₀).X k).p0 = 0 ∧ IsStrictDom ((T.U j T.σ₀).X k) (laR T j wL k) ∧ ∀ (τ : ((T.U j T.σ₀).X k).Ψ) (a b : Fin D.R.r), (b : ℕ) = a + 1 → (laR T j wF k - kapW ((T.U j T.σ₀).X k) - WeightFamilies.dimY D j • laR T j wL k) τ b + 2 * (laR T j wL k τ a - laR T j wL k τ b) ≤ (laR T j wF k - kapW ((T.U j T.σ₀).X k) - WeightFamilies.dimY D j • laR T j wL k) τ a := by
  first | exact @GlobalTheory.RunWeightDomDef.run_weight_dom_definite | exact GlobalTheory.RunWeightDomDef.run_weight_dom_definite | (intros; apply GlobalTheory.RunWeightDomDef.run_weight_dom_definite <;> assumption)
