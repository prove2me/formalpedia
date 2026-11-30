-- Prove2me | solution 1 for PositivityTheory.Xgp.tsg_smul.toWt_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:01.353779+00:00
-- url     : https://prove2.me/submissions/d5c87597-29e6-445b-9926-69a1a3dd59bc

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_af.hex_67.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XTsgSmul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.tsg_smul
namespace PositivityTheory.Xgp.tsg_smul
theorem _root_.solution (Ψ : Type) (N : ℕ) :
    Function.Injective (toWt : MvPolynomial (Ψ × Fin N) ℝ → MvPolynomial (Ψ × Fin N) ℝ) := by
  classical
  let S : Ψ × Fin N → MvPolynomial (Ψ × Fin N) ℝ := fun p => ∑ k ∈ Finset.Ici p.2, X (p.1, k)
  have key : ∀ p, aeval S (gapX p) = X p := by
    intro p
    obtain ⟨a, i⟩ := p
    have h1 : Finset.Ici i = insert i (Finset.Ioi i) := (Finset.Ioi_insert i).symm
    simp only [gapX]
    split_ifs with h
    · have h2 : Finset.Ioi i = Finset.Ici (⟨i.1 + 1, h⟩ : Fin N) := by
        ext k
        simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val, Fin.val_mk]
        omega
      have hn : i ∉ Finset.Ici (⟨i.1 + 1, h⟩ : Fin N) := by
        simp only [Finset.mem_Ici, Fin.le_iff_val_le_val, Fin.val_mk]
        omega
      simp only [S, map_sub, aeval_X, h1, h2]
      rw [Finset.sum_insert hn]
      ring
    · have h2 : Finset.Ioi i = ∅ := by
        ext k
        constructor
        · intro hk
          rw [Finset.mem_Ioi, Fin.lt_iff_val_lt_val] at hk
          have := k.isLt
          exfalso
          omega
        · intro hk
          simp at hk
      simp only [S, map_sub, map_zero, aeval_X, h1, h2, sub_zero]
      simp
  have hcomp : (aeval S).comp (toWt : MvPolynomial (Ψ × Fin N) ℝ →ₐ[ℝ] _) = AlgHom.id ℝ _ := by
    apply MvPolynomial.algHom_ext
    intro p
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    show aeval S (aeval gapX (X p)) = X p
    rw [aeval_X, key]
  have e : ∀ q, aeval S (toWt q) = q := fun q => by
    simpa using AlgHom.congr_fun hcomp q
  intro f g hfg
  rw [← e f, ← e g, hfg]
end PositivityTheory.Xgp.tsg_smul
