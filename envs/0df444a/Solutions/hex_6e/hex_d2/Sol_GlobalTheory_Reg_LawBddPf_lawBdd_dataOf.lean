-- Prove2me | solution 1 for GlobalTheory.Reg.LawBddPf.lawBdd_dataOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:24:08.734471+00:00
-- url     : https://prove2.me/submissions/c840a97f-e70e-44fd-9ba9-7602326d2a15

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LawBddDataOf
import Theorems.hex_d2.hex_de.Thm_GlobalTheory_Reg_LawBddPf_bdd_gen
import Theorems.hex_4e.hex_8c.Thm_GlobalTheory_Reg_LawBddPf_bdd_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameNorm GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.LawBddPf
namespace GlobalTheory.Reg.LawBddPf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), ∀ [Fintype (Comp Xo c)] (h : GenFrEx Xo c) (δ : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → Ix Dw → ℤ) (fn : ∀ σ : c.F →+* ℂ, FrPt Xo c (CAt σ) → Ix Dw → ℝ) (yP : ∀ Z : Comp Xo c, ∀ P : Om Z →+* ℂ, FrPt Xo c (CAt (sgOf P))) (Dd N T i g0 : ℕ) (cc : ℝ) (uL uF uka ude uet uta1 uta2 : WtR E) (wR : Fin (N + 1) → Rul Xo c) (jc : Comp Xo c → Fin (N + 1)) (np : ℕ) (thpR : Fin np → Rul Xo c) (n0 : ℕ) (th0R : Fin n0 → Rul Xo c) (uF0 : WtR E) (nk : ℕ) (thkR : Fin nk → Rul Xo c) (MR : Set (Rul Xo c)) (etR ta1R ta2R : Rul Xo c) (nu : HeightOneSpectrum (𝓞 c.F) → ℝ) (ip : (c.F →+* ℂ) → (∀ Z : Comp Xo c, AC Z) → (∀ Z : Comp Xo c, AC Z) → ℂ) (wsize : WTZ E → ℝ) (DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r : ℝ), ValAtCx h yP → (∀ k, wR k ∈ sec Xo c uL.1 uL.2 ∧ SupBdd Xo c fn uL.1 uL.2 (wR k)) → (∀ k, thpR k ∈ sec Xo c uF.1 uF.2 ∧ SupBdd Xo c fn uF.1 uF.2 (thpR k)) → (etR ∈ sec Xo c uet.1 uet.2 ∧ SupBdd Xo c fn uet.1 uet.2 etR) → (ta1R ∈ sec Xo c uta1.1 uta1.2 ∧ SupBdd Xo c fn uta1.1 uta1.2 ta1R) → (ta2R ∈ sec Xo c uta2.1 uta2.2 ∧ SupBdd Xo c fn uta2.1 uta2.2 ta2R) → wtZ uet.1 uet.2 = (i * g0) • wtZ ude.1 ude.2 → wtZ uta1.1 uta1.2 = (2 : ℕ) • (wtZ uL.1 uL.2 - wtZ ude.1 ude.2) → wtZ uta2.1 uta2.2 = (Dd + 4 : ℕ) • wtZ uL.1 uL.2 - wtZ uF.1 uF.2 → LawBdd (dataOf h δ fn yP Dd N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r) := by
  intro E _ _ _ H Dw l Xo c _ h δ fn yP Dd N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r hcx hw hth het hta1 hta2 e1 e2 e3
  unfold LawBdd
  set D := dataOf h δ fn yP Dd N T i g0 cc uL uF uka ude uet uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR etR ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r with hD
  intro sg G F
  rintro (⟨hF, rfl⟩ | ⟨hF, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · refine bdd_span _ sg _ ?_ F hF
    rintro _ ⟨k, rfl⟩
    exact bdd_gen hcx (hw k).1 (hw k).2 sg
  · refine bdd_span _ sg _ ?_ F hF
    rintro _ ⟨k, rfl⟩
    exact bdd_gen hcx (hth k).1 (hth k).2 sg
  · have hG : D.n1 • D.wde = wtZ uet.1 uet.2 := by rw [hD]; exact e1.symm
    rw [hG]
    exact bdd_gen hcx het.1 het.2 sg
  · have hG : 2 • D.G1 = wtZ uta1.1 uta1.2 := by rw [hD]; exact e2.symm
    rw [hG]
    exact bdd_gen hcx hta1.1 hta1.2 sg
  · have hG : D.G2 = wtZ uta2.1 uta2.2 := by rw [hD]; exact e3.symm
    rw [hG]
    exact bdd_gen hcx hta2.1 hta2.2 sg
end GlobalTheory.Reg.LawBddPf
