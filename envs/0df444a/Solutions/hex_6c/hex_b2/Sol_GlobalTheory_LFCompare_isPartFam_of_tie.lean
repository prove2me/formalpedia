-- Prove2me | solution 1 for GlobalTheory.LFCompare.isPartFam_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:19.063394+00:00
-- url     : https://prove2.me/submissions/cff5cd26-fcae-4a58-923f-8bf0554d55f7

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_4b.hex_0d.Thm_GlobalTheory_LFCompare_ne_zero_of_hwOK
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_0f.hex_2a.Thm_GlobalTheory_Harm_half_cases
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Harm_mem_HHa_iff_rename
import Theorems.hex_ff.hex_3e.Thm_GlobalTheory_Harm_rowDegree_le_of_rowAdd_eq
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H} {Dw : Datum H} {c : Coeff l}
  {a : (E →+* ℂ) × ℕ → ℕ} {Ix : Type} [Fintype Ix]
variable {lam : Ix → DomWeight n} {io : VVc c lam →ₗ[c.F] MvPolynomial (LtN Dw n) c.F} {hw : VVc c lam}
  {cga : Matrix (Fin n) (Fin n) E → c.F} {nab0 : Submodule (𝓞 c.F) (VVc c lam)}
namespace GlobalTheory.LFCompare
theorem _root_.solution {emb : Ix → E →+* c.F} (hok : hwOK c lam hw)
    (h : IoLF (Dw := Dw) c a io (rhoM c emb lam) cga nab0 hw (pG (Dw := Dw) c a n)) : IsPartFam Dw a := by
  obtain ⟨-, hinj, hrange, -⟩ := h
  obtain ⟨Q, hQ, hQ0⟩ : ∃ Q ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)),
      Q ≠ 0 := by
    by_contra hne
    push Not at hne
    have := LinearMap.mem_range_self io hw
    rw [hrange, Submodule.span_eq_bot.2 hne, Submodule.mem_bot] at this
    exact ne_zero_of_hwOK hok (hinj (this.trans (map_zero io).symm))
  obtain ⟨-, h₂, h₃⟩ := (Harm.mem_HHa_iff_rename (Ψ := InPsi H) (ComplexEmbedding.involutive_conjugate E)
    (Harm.not_mem_hostType_iff H) (fun _ => Harm.mult_of_mem Dw) (fun _ => Harm.mult_conjEmb_of_mem Dw) _ Q).1 hQ
  have key (t : Psi H) (r r' : Fin Dw.p ⊕ Fin Dw.q) (hr : Harm.RowLT r r') :=
    Harm.rowDegree_le_of_rowAdd_eq hr.ne (fun e => hQ0 (rename_injective _ (Equiv.injective _)
      (e.trans (map_zero _).symm))) (h₂ t r) (h₂ t r') (h₃ t r r' hr)
  intro σ i j hij hj
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases Harm.half_cases (Ψ := InPsi H) (ComplexEmbedding.involutive_conjugate E)
    (Harm.not_mem_hostType_iff H) σ with hσ | ⟨τ, hτ, rfl⟩
  · rw [Harm.mult_of_mem Dw hσ] at hj
    exact key ⟨σ, hσ⟩ (Sum.inl ⟨i, hlt.trans hj⟩) (Sum.inl ⟨j, hj⟩) hlt
  · replace hj : j < Dw.q := Harm.mult_conjEmb_of_mem Dw hτ ▸ hj
    exact key ⟨τ, hτ⟩ (Sum.inr ⟨i, hlt.trans hj⟩) (Sum.inr ⟨j, hj⟩) hlt
end GlobalTheory.LFCompare
