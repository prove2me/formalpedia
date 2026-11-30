-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.expAct_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:05:15.124749+00:00
-- url     : https://prove2.me/submissions/18c2de7c-4dd2-4b89-aa69-4fba8cf615de

import Definitions.hex_64.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpAct
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_a0.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ActLin
import Definitions.hex_11.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_PderivSecondEvFirstPointEqZero
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_a5.hex_b0.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActPf
import Theorems.hex_ec.hex_b5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpActPf_has_subst_family_of_const
import Theorems.hex_a9.hex_04.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpActPf_eval_single_eq_subst
import Theorems.hex_d1.hex_bc.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpActPf_subst_family_comp
import Theorems.hex_4a.hex_f7.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpActPf_coeff_single_subst
import Theorems.hex_55.hex_43.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpActPf_eq_linear
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_4e.hex_d8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_const_subst0
import Theorems.hex_80.hex_be.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_hasSubst0
import Theorems.hex_42.hex_ba.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_hasSubst_cpy
import Theorems.hex_07.hex_c4.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_subst_sum__259da4521e82
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_55.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_logSt
import Theorems.hex_62.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_action_linear
import Theorems.hex_e2.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_addition_linear
import Theorems.hex_90.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_formal_exp_law


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing ExpTieAlg ExpActPf
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {S : Type}
    [CommRing S] [Algebra ℚ S] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB S d O) (uvec : Lt1 Dw → Fin d → S)
    (φ : Fin d → MvPowerSeries (Fin 1 × Fin (dL Dw)) S) (hφ : IsExpOf B.G.F uvec φ) (a : O) (cA : Lt1 Dw → S)
    (hE : ∀ (ℓ : Lt1 Dw) (i : Fin d), ∑ j, dLin (B.A.act a) i j * uvec ℓ j = cA ℓ * uvec ℓ i) (j : Fin d) :
    subst (fam1 φ) (B.A.act a j) =
      subst (fun q : Fin 1 × Fin (dL Dw) => cA ((ltIdx Dw).symm q.2) • (X q : MvPowerSeries (Fin 1 × Fin (dL Dw)) S))
        (φ j) := by
  classical
  obtain ⟨ℓ, hℓ0, hℓ1, hℓadd⟩ := LogPf.logSt S d B.G
  obtain ⟨ε, hinv, -⟩ := formal_exp_law S d B.G ℓ hℓ0 hℓ1 hℓadd
  have hφ0 := hφ.const
  have hA0 : ∀ i, constantCoeff (B.A.act a i) = 0 := B.A.const a
  have hF0 : ∀ i, constantCoeff (B.G.F i) = 0 := B.G.const
  set w : Fin (dL Dw) → Fin d → S := fun q i => uvec ((ltIdx Dw).symm q) i with hw
  have hlin : ∀ q i, coeff (Finsupp.single ((0 : Fin 1), q) 1) (φ i) = w q i := by
    intro q i
    have := hφ.lin ((ltIdx Dw).symm q) i
    simpa [w] using this
  have hGF : B.G.add (pt S (n := 2) d 0) (pt S (n := 2) d 1) = B.G.F := by
    funext i
    show ev (n := 2) ![pt S d 0, pt S d 1] (B.G.F i) = B.G.F i
    unfold ev
    have : (fun p : Fin 2 × Fin d => (![pt S d 0, pt S d 1] : Fin 2 → Pt S 2 d) p.1 p.2) = X := by
      funext p; rcases p with ⟨b, i⟩; fin_cases b <;> rfl
    rw [this, subst_self]; rfl

  have hBs : HasSubst (fun r : Fin 1 × Fin (dL Dw) =>
      (X ((0 : Fin 2), r.2) + X ((1 : Fin 2), r.2) : MvPowerSeries (Fin 2 × Fin (dL Dw)) S)) :=
    hasSubst0 fun r => by simp
  have hA2 : HasSubst (fun p : Fin 2 × Fin d => subst (cpy (S := S) p.1) (φ p.2)) :=
    hasSubst0 fun p => constantCoeff_subst_eq_zero (hasSubst_cpy _) (fun r => by simp [cpy]) (hφ0 p.2)
  have hadd : ∀ i, ev (n := 2) ![pt S (dL Dw) 0 + pt S (dL Dw) 1] (subst (fam1 φ) (ℓ i)) =
      ev (n := 2) ![pt S (dL Dw) 0] (subst (fam1 φ) (ℓ i)) + ev (n := 2) ![pt S (dL Dw) 1] (subst (fam1 φ) (ℓ i)) := by
    intro i
    rw [eval_single_eq_subst, eval_single_eq_subst, eval_single_eq_subst]
    have hl : subst (fam1 B.G.F) (ℓ i) =
        subst (fam1 (pt S (n := 2) d 0)) (ℓ i) + subst (fam1 (pt S (n := 2) d 1)) (ℓ i) := by
      have := congrFun hℓadd i
      simp only [comp1, Pi.add_apply, eval_single_eq_subst, hGF] at this
      exact this
    have e1 : subst (fam1 (pt S (dL Dw) 0 + pt S (dL Dw) 1)) (subst (fam1 φ) (ℓ i)) =
        subst (fun p : Fin 2 × Fin d => subst (cpy (S := S) p.1) (φ p.2)) (subst (fam1 B.G.F) (ℓ i)) := by
      rw [subst_comp_subst_apply (has_subst_family_of_const hφ0) (hasSubst0 fun r => by simp [pt]),
        subst_comp_subst_apply (has_subst_family_of_const hF0) hA2]
      congr 1
      funext p
      exact (hφ.hom p.2).symm
    rw [e1, hl, subst_add hA2, subst_comp_subst_apply (has_subst_family_of_const (fun j => by simp [pt])) hA2,
      subst_comp_subst_apply (has_subst_family_of_const (fun j => by simp [pt])) hA2,
      subst_comp_subst_apply (has_subst_family_of_const hφ0) (hasSubst0 fun r => by simp [pt]),
      subst_comp_subst_apply (has_subst_family_of_const hφ0) (hasSubst0 fun r => by simp [pt])]
    congr 1 <;> congr 1 <;> funext p <;> (simp only [pt, fam1, subst_X hA2]; rfl)

  have hlam : ∀ i, subst (fam1 φ) (ℓ i) = ∑ q, C (w q i) * X ((0 : Fin 1), q) := by
    intro i
    have h1 := addition_linear S (dL Dw) (subst (fam1 φ) (ℓ i)) (hadd i)
    rw [eq_linear _ h1]
    apply Finset.sum_congr rfl
    intro q _
    congr 2
    rw [coeff_single_subst (fam1 φ) (fun p => hφ0 p.2) (ℓ i) ((0 : Fin 1), q), Fintype.sum_prod_type,
      Fin.sum_univ_one]
    have hd : ∀ k, coeff (Finsupp.single ((0 : Fin 1), k) 1) (ℓ i) = (1 : Matrix (Fin d) (Fin d) S) i k := by
      intro k; rw [← hℓ1]; rfl
    simp only [fam1, hlin, hd, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]

  have hε0 : ∀ i, constantCoeff (ε i) = 0 := hinv.1
  have hεℓ : ∀ k, subst (fam1 ℓ) (ε k) = X ((0 : Fin 1), k) := by
    intro k
    have := congrFun hinv.2.2.1 k
    simpa [comp1, eval_single_eq_subst, pt] using this
  have hact := action_linear S d O B ℓ ε hℓ0 hℓ1 hℓadd hinv a
  have hcε : ∀ k, constantCoeff (subst (fam1 ε) (B.A.act a k)) = 0 := fun k => by
    rw [const_subst0 (a := fam1 ε) (fun p => hε0 p.2)]; exact hA0 k
  have hℓA : ∀ i, subst (fam1 (B.A.act a)) (ℓ i) = ∑ k, C (dLin (B.A.act a) i k) * ℓ k := by
    intro i
    have hAk : ∀ k, B.A.act a k = subst (fam1 ℓ) (subst (fam1 ε) (B.A.act a k)) := by
      intro k
      rw [subst_family_comp hℓ0 hε0]
      have h2 : (fam1 fun j => subst (fam1 ℓ) (ε j)) = (X : Fin 1 × Fin d → PS S 1 d) := by
        funext p; rcases p with ⟨i, j⟩; fin_cases i; exact hεℓ j
      rw [h2, subst_self]; rfl
    have hi := hact i
    have hcomp : comp1 (B.A.act a) ε = fun k => subst (fam1 ε) (B.A.act a k) := by
      funext k; exact eval_single_eq_subst _ _
    rw [comp1, eval_single_eq_subst, hcomp] at hi
    calc subst (fam1 (B.A.act a)) (ℓ i)
        = subst (fam1 fun k => subst (fam1 ℓ) (subst (fam1 ε) (B.A.act a k))) (ℓ i) := by
          congr 1; funext p; exact hAk p.2
      _ = subst (fam1 ℓ) (subst (fam1 fun k => subst (fam1 ε) (B.A.act a k)) (ℓ i)) :=
          (subst_family_comp hℓ0 hcε _).symm
      _ = subst (fam1 ℓ) (∑ k, C (dLin (B.A.act a) i k) * X ((0 : Fin 1), k)) := by rw [hi]
      _ = ∑ k, C (dLin (B.A.act a) i k) * ℓ k := by
          rw [subst_sum' (has_subst_family_of_const hℓ0)]
          apply Finset.sum_congr rfl
          intro k _
          rw [subst_mul (has_subst_family_of_const hℓ0), subst_C, subst_X (has_subst_family_of_const hℓ0)]

  set D : Fin 1 × Fin (dL Dw) → MvPowerSeries (Fin 1 × Fin (dL Dw)) S :=
    fun q => cA ((ltIdx Dw).symm q.2) • (X q : MvPowerSeries (Fin 1 × Fin (dL Dw)) S) with hDdef
  have hD : HasSubst D := hasSubst0 fun q => by simp [D]
  have hP0 : ∀ k, constantCoeff (subst (fam1 φ) (B.A.act a k)) = 0 := fun k => by
    rw [const_subst0 (a := fam1 φ) (fun p => hφ0 p.2)]; exact hA0 k
  have hQ0 : ∀ k, constantCoeff (subst D (φ k)) = 0 := fun k =>
    constantCoeff_subst_eq_zero hD (fun q => by simp [D]) (hφ0 k)
  have hLP : ∀ i, subst (fam1 fun k => subst (fam1 φ) (B.A.act a k)) (ℓ i) =
      ∑ q, C (cA ((ltIdx Dw).symm q) * w q i) * X ((0 : Fin 1), q) := by
    intro i
    rw [← subst_family_comp hφ0 hA0, hℓA i, subst_sum' (has_subst_family_of_const hφ0)]
    simp_rw [subst_mul (has_subst_family_of_const hφ0), subst_C, hlam, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    have := hE ((ltIdx Dw).symm q) i
    simpa [w] using this
  have hLQ : ∀ i, subst (fam1 fun k => subst D (φ k)) (ℓ i) =
      ∑ q, C (cA ((ltIdx Dw).symm q) * w q i) * X ((0 : Fin 1), q) := by
    intro i
    rw [show (fam1 fun k => subst D (φ k)) = fun s => subst D (fam1 φ s) from rfl,
      ← subst_comp_subst_apply (has_subst_family_of_const hφ0) hD, hlam i, subst_sum' hD]
    apply Finset.sum_congr rfl
    intro q _
    rw [subst_mul hD, subst_C, subst_X hD]
    simp only [D, smul_eq_C_mul, map_mul]
    ring

  have hX : ∀ (P : Fin d → MvPowerSeries (Fin 1 × Fin (dL Dw)) S), (∀ k, constantCoeff (P k) = 0) →
      P j = subst (fam1 fun i => subst (fam1 P) (ℓ i)) (ε j) := by
    intro P hP
    rw [← subst_family_comp hP hℓ0, hεℓ j, subst_X (has_subst_family_of_const hP)]
  rw [hX _ hP0, hX _ hQ0]
  congr 1
  funext p
  exact (hLP p.2).trans (hLQ p.2).symm
end Formalism.MainNotions.ModuliIntegralCharts.H1
