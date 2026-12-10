-- Prove2me | solution 1 for GlobalTheory.RowLevel.Std.lift_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:13:20.334696+00:00
-- url     : https://prove2.me/submissions/2cf3a644-6458-448a-a20a-92b4fd1e46f8

import Mathlib
import Definitions.hex_ce.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TargetLaw
import Definitions.hex_34.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLocalSourceLevelCharacter
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FoldrExtract
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdLocalParts
import Definitions.hex_c9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftLaws
import Theorems.hex_55.hex_97.Thm_GlobalTheory_RowLevel_Std_tgt_law
import Theorems.hex_06.hex_0b.Thm_GlobalTheory_RowLevel_Std_src_law
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LocMod GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain ValuativeRel
open GlobalTheory.LocMod GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain ValuativeRel GlobalTheory.RowLevel.Std
namespace GlobalTheory.RowLevel.Std
theorem _root_.solution : ∀ (D : D7) (c : Comm D) (v : VCom c) (n : ℕ) (G : Fin n → GLoc v), IsStdChar D c.ψ (-1) → v.Is → GPin G → ∀ t : Tup c, t.Is → (∀ i, (G i).Chars t) → ∀ j σ (_ : j + 2 * σ + 2 = D.R.m), (∀ k ∈ v.JG (j + 1), ∃ a, a ≠ 0 ∧ GLam G (j + 1) k a ∧ ∀ f, Vac c.ψ _ _ (v.N j) (v.N (j + 1)) (· ∈ v.gP) f → t.om j (1, k) (comb c.ψ _ _ (v.eG j) f) = a⁻¹ • comb c.ψ _ _ (v.eG j) f) ∧ (∀ k ∈ v.JG j, ∃ a, a ≠ 0 ∧ GLam G j k a ∧ ∀ f, Vac c.ψ _ _ (v.N j) (v.N (j + 1)) (· ∈ v.gP) f → t.om j (k, 1) (comb c.ψ _ _ (v.eG j) f) = a • comb c.ψ _ _ (v.eG j) f) ∧ (0 < σ → (∀ k ∈ v.JG (j + 1 + 1), ∃ a, a ≠ 0 ∧ GLam G (j + 1 + 1) k a ∧ ∀ f, Vac c.ψ _ _ (v.N (j + 1)) (v.N (j + 1 + 1)) (· ∈ v.gP) f → t.om (j + 1) (1, k) (comb c.ψ _ _ (v.eG (j + 1)) f) = a⁻¹ • comb c.ψ _ _ (v.eG (j + 1)) f) ∧ ∀ k ∈ v.JG (j + 1), ∃ a, a ≠ 0 ∧ GLam G (j + 1) k a ∧ ∀ f, Vac c.ψ _ _ (v.N (j + 1)) (v.N (j + 1 + 1)) (· ∈ v.gP) f → t.om (j + 1) (k, 1) (comb c.ψ _ _ (v.eG (j + 1)) f) = a • comb c.ψ _ _ (v.eG (j + 1)) f) := by
  intro D c v n G hc hv hG t ht hch j σ hσ
  have hm : j + 1 < D.R.m := by omega
  have wBF : IsWeilDatumO c.ψ (c.V j) (c.V (j + 1)) (t.sBF j σ hσ).χV (t.sBF j σ hσ).χW (t.om j) := by
    have := (t.sBF j σ hσ).weil
    rw [(ht.sBF j σ hσ).1] at this
    exact this
  have chBF : ∀ i, ∃ μ : ℕ → (G i).kˣ →* ℂˣ, (∀ l, IsTame (μ l)) ∧
      (∀ l (x : (G i).kˣ), valuation (G i).k (x : (G i).k) = 1 → μ l x = (G i).S.μ l x) ∧
      (ofSplit (G i).q).IsComp (t.sBF j σ hσ).χV⁻¹ (μ (j + 1)) ∧
      ∃ μ', (ofSplit (G i).q).IsComp (t.sBF j σ hσ).χW μ' ∧
        ∀ x : (G i).kˣ, valuation (G i).k (x : (G i).k) = 1 → μ' x * μ (j + 1) x = 1 := fun i => by
    obtain ⟨μ, h1, h2, h3, -⟩ := hch i
    exact ⟨μ, h1, h2, (h3 j σ hσ).1, (h3 j σ hσ).2⟩
  refine ⟨tgt_law G hc hv hG hm wBF chBF, src_law G hc hv hG hm wBF chBF, fun hσ0 => ?_⟩
  obtain ⟨σ', rfl⟩ : ∃ σ', σ = σ' + 1 := ⟨σ - 1, by omega⟩
  have hm' : j + 1 + 1 < D.R.m := by omega
  have wFB : IsWeilDatumO c.ψ (c.V (j + 1)) (c.V (j + 1 + 1)) (t.sFB j σ' hσ).χV (t.sFB j σ' hσ).χW (t.om (j + 1)) := by
    have := (t.sFB j σ' hσ).weil
    rw [(ht.sFB j σ' hσ).1] at this
    exact this
  have chFB : ∀ i, ∃ μ : ℕ → (G i).kˣ →* ℂˣ, (∀ l, IsTame (μ l)) ∧
      (∀ l (x : (G i).kˣ), valuation (G i).k (x : (G i).k) = 1 → μ l x = (G i).S.μ l x) ∧
      (ofSplit (G i).q).IsComp (t.sFB j σ' hσ).χV⁻¹ (μ (j + 1 + 1)) ∧
      ∃ μ', (ofSplit (G i).q).IsComp (t.sFB j σ' hσ).χW μ' ∧
        ∀ x : (G i).kˣ, valuation (G i).k (x : (G i).k) = 1 → μ' x * μ (j + 1 + 1) x = 1 := fun i => by
    obtain ⟨μ, h1, h2, -, h4⟩ := hch i
    exact ⟨μ, h1, h2, (h4 j σ' hσ).1, (h4 j σ' hσ).2⟩
  exact ⟨tgt_law G hc hv hG hm' wFB chFB, src_law G hc hv hG hm' wFB chFB⟩
end GlobalTheory.RowLevel.Std
