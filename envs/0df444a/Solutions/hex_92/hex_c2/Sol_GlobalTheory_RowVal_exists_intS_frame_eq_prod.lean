-- Prove2me | solution 1 for GlobalTheory.RowVal.exists_intS_frame_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:14:54.686442+00:00
-- url     : https://prove2.me/submissions/fb7f32c3-6803-443d-b2b7-b17934788746

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_33.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralSeriesFrameEqProdRows
import Theorems.hex_c6.hex_88.Thm_GlobalTheory_RowVal_PlaneRead_comb_cc
import Theorems.hex_fd.hex_b9.Thm_GlobalTheory_RowVal_PlaneRead_expAt_cc
import Theorems.hex_f9.hex_8d.Thm_GlobalTheory_RowVal_PlaneRead_subst_endomorphismSeries_expAt
import Theorems.hex_8d.hex_88.Thm_GlobalTheory_RowVal_PlaneRead_subst_hEnd_expAt
import Theorems.hex_8b.hex_d8.Thm_GlobalTheory_RowVal_PlaneRead_hEnd_cc
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_eb.hex_26.Thm_GlobalTheory_RowVal_EndCalc_comp_cc
import Theorems.hex_21.hex_df.Thm_GlobalTheory_RowVal_EndCalc_constantCoeff_expMulLog
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_RowVal_EndCalc_h_cc
import Theorems.hex_e8.hex_19.Thm_GlobalTheory_RowVal_EndCalc_subst_lin
import Theorems.hex_bd.hex_7e.Thm_GlobalTheory_RowVal_cc_subst
import Theorems.hex_b2.hex_2c.Thm_GlobalTheory_RowVal_intS_prod
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_RowVal_intS_subst
import Theorems.hex_56.hex_91.Thm_GlobalTheory_RowVal_mvExp_sum
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_RowVal_subst_mvExp
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowVal
open PlaneRead EndCalc
namespace GlobalTheory.RowVal
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (d : ℕ) (Orb : Type) [Fintype Orb] (I : Orb → Fin 2 → Type) [∀ o g, Fintype (I o g)] (κ : Type) [Fintype κ] [DecidableEq κ] (X : ∀ o, RawChart C d (I o) κ) (d₀ : ℕ) (I₀ : Fin 2 → Type) [∀ g, Fintype (I₀ g)] (X₀ : RawChart C d₀ I₀ κ), RLaw X₀ V → (∀ o, (X o).ex = X₀.ex ∧ (X o).h = X₀.h ∧ (X o).k = X₀.k) → ∀ (π : Orb → Fin 2 → Matrix κ κ C) (W : Matrix κ κ C), (∀ o g, IntEnd X₀ V (π o g)) → (∀ o g c, (π o g).mulVec ((X o).u g c) = (X o).u g c) → (∀ o g o' g' c, (o, g) ≠ (o', g') → (π o g).mulVec ((X o').u g' c) = 0) → (∑ o, hEnd X₀ (π o 0) (π o 1)) - hEnd X₀ (∑ o, ∑ g, π o g) (W * ∑ o, ∑ g, π o g) ∈ logInt V κ → ∀ gr : ∀ o, MvPowerSeries (WV (I o)) C, (∀ o, gr o ∈ ExpInt (X o) V) → ∃ F : MvPowerSeries κ C, IntS V F ∧ MvPowerSeries.subst (fun x : κ => MvPowerSeries.subst (fun i : κ => ∑ w : WVO I, (X w.1).u w.2.1 w.2.2 i • (MvPowerSeries.X w : MvPowerSeries (WVO I) C)) (X₀.ex x)) (F * mvExp ((X₀.k : C) • hEnd X₀ 1 W)) = ∏ o, MvPowerSeries.subst (fun w : WV (I o) => (MvPowerSeries.X (⟨o, w⟩ : WVO I) : MvPowerSeries (WVO I) C)) (gr o * mvExp (X o).hRow) := by
  intro C _ _ V d Orb _ I _ κ _ _ X d₀ I₀ _ X₀ H hX π W hπ hfix hkill hD gr hgr
  classical
  choose f hf hgf using hgr
  let u : WVO I → κ → C := fun w => (X w.1).u w.2.1 w.2.2
  set P : Matrix κ κ C := ∑ o, ∑ g, π o g with hP
  set D := (∑ o, hEnd X₀ (π o 0) (π o 1)) - hEnd X₀ P (W * P) with hDdef
  have cX : ∀ s : κ, MvPowerSeries.constantCoeff (MvPowerSeries.X s : MvPowerSeries κ C) = 0 :=
    fun s => MvPowerSeries.constantCoeff_X s
  have cπ : ∀ o (p : Fin 2 × κ), MvPowerSeries.constantCoeff
      (endP X₀ (π o p.1) (MvPowerSeries.X : κ → MvPowerSeries κ C) p.2) = 0 := fun o p => constantCoeff_expMulLog H cX _ _
  have hkD : (X₀.k : C) • D ∈ logInt V κ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem _ hD _
  let r : ∀ o, WV (I o) → MvPowerSeries (WVO I) C := fun o w => MvPowerSeries.X (⟨o, w⟩ : WVO I)
  have cr : ∀ o w, MvPowerSeries.constantCoeff (r o w) = 0 := fun o w => MvPowerSeries.constantCoeff_X _
  have hr := fun o => MvPowerSeries.hasSubst_of_constantCoeff_zero (cr o)
  have ce := expAt_cc H u
  have he := MvPowerSeries.hasSubst_of_constantCoeff_zero ce
  have cE : ∀ o (p : Fin 2 × κ), MvPowerSeries.constantCoeff ((X o).expPt p.1 p.2) = 0 := by
    intro o p
    unfold RawChart.expPt
    rw [cc_subst (fun i => comb_cc (fun c => (X o).u p.1 c i) (fun c => (⟨p.1, c⟩ : WV (I o)))), (hX o).1, H.exc]
  have hpt : ∀ o g x, expAt X₀ (fun w => (π o g).mulVec (u w)) x =
      MvPowerSeries.subst (r o) ((X o).expPt g x) := by
    intro o g x
    unfold RawChart.expPt expAt
    rw [comp_cc (fun i => comb_cc (fun c => (X o).u g c i) (fun c => (⟨g, c⟩ : WV (I o)))) (cr o), (hX o).1]
    congr 1
    funext i
    rw [subst_lin (cr o), Fintype.sum_sigma, Finset.sum_eq_single o, Fintype.sum_sigma, Finset.sum_eq_single g]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [MvPowerSeries.subst_X (hr o)]
      show (π o g).mulVec ((X o).u g c) i • _ = _
      rw [hfix]
    · intro g' _ hg
      refine Finset.sum_eq_zero fun c _ => ?_
      show (π o g).mulVec ((X o).u g' c) i • _ = _
      rw [hkill o g o g' c (by simp [Ne.symm hg]), Pi.zero_apply, zero_smul]
    · simp
    · intro o' _ ho
      refine Finset.sum_eq_zero fun c _ => ?_
      show (π o g).mulVec ((X o').u c.1 c.2) i • _ = _
      rw [hkill o g o' c.1 c.2 (by simp [Ne.symm ho]), Pi.zero_apply, zero_smul]
    · simp
  have hPu : ∀ w, P.mulVec (u w) = u w := by
    rintro ⟨o, g, c⟩
    show P.mulVec ((X o).u g c) = (X o).u g c
    rw [hP, Matrix.sum_mulVec, Finset.sum_eq_single o, Matrix.sum_mulVec, Finset.sum_eq_single g, hfix]
    · intro g' _ hg
      exact hkill o g' o g c (by simp [hg])
    · simp
    · intro o' _ ho
      rw [Matrix.sum_mulVec]
      exact Finset.sum_eq_zero fun g' _ => hkill o' g' o g c (by simp [ho])
    · simp
  have h1 : MvPowerSeries.subst (expAt X₀ u) (hEnd X₀ P (W * P)) =
      MvPowerSeries.subst (expAt X₀ u) (hEnd X₀ 1 W) := by
    simp only [subst_hEnd_expAt H, ← Matrix.mulVec_mulVec, hPu, Matrix.one_mulVec]
  have h2 : ∀ o, (X₀.k : C) • MvPowerSeries.subst (expAt X₀ u) (hEnd X₀ (π o 0) (π o 1)) =
      MvPowerSeries.subst (r o) (X o).hRow := by
    intro o
    unfold RawChart.hRow
    rw [MvPowerSeries.subst_smul (hr o), comp_cc (cE o) (cr o), subst_hEnd_expAt H, (hX o).2.1, (hX o).2.2]
    unfold hAt
    congr 2
    funext p
    obtain ⟨g, x⟩ := p
    fin_cases g
    · simpa using hpt o 0 x
    · simpa using hpt o 1 x
  have cH : ∀ o, MvPowerSeries.constantCoeff (X o).hRow = 0 := by
    intro o
    unfold RawChart.hRow
    rw [MvPowerSeries.constantCoeff_smul, cc_subst (cE o), (hX o).2.1, h_cc H, smul_zero]
  have c1 : MvPowerSeries.constantCoeff ((X₀.k : C) • hEnd X₀ 1 W) = 0 := by
    rw [MvPowerSeries.constantCoeff_smul, hEnd_cc H, smul_zero]
  have h3 : MvPowerSeries.subst (expAt X₀ u) ((X₀.k : C) • D + (X₀.k : C) • hEnd X₀ 1 W) =
      ∑ o, MvPowerSeries.subst (r o) (X o).hRow := by
    rw [← smul_add, MvPowerSeries.subst_smul he, MvPowerSeries.subst_add he, ← h1, ← MvPowerSeries.subst_add he,
      hDdef, sub_add_cancel, ← MvPowerSeries.substAlgHom_apply he, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [MvPowerSeries.substAlgHom_apply, h2]
  refine ⟨(∏ o, MvPowerSeries.subst (fun p : Fin 2 × κ =>
    endP X₀ (π o p.1) (MvPowerSeries.X : κ → MvPowerSeries κ C) p.2) (f o)) * mvExp ((X₀.k : C) • D),
    intS_mul (intS_prod _ fun o => intS_subst (cπ o) (fun p => hπ o p.1 p.2) (hf o)) hkD.2, ?_⟩
  show MvPowerSeries.subst (expAt X₀ u) _ = ∏ o, MvPowerSeries.subst (r o) _
  rw [mul_assoc, ← mvExp_add hkD.1 c1, MvPowerSeries.subst_mul he,
    subst_mvExp ce (by rw [map_add, hkD.1, c1, add_zero]), h3,
    mvExp_sum _ (fun o => by rw [cc_subst (cr o), cH]), ← MvPowerSeries.substAlgHom_apply he, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_mul (hr o), subst_mvExp (cr o) (cH o), hgf o,
    comp_cc (cπ o) ce, comp_cc (cE o) (cr o)]
  simp only [subst_endomorphismSeries_expAt H, hpt]
end GlobalTheory.RowVal
