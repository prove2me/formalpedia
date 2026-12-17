-- Prove2me | solution 1 for GlobalTheory.FlagCls.matIso_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:43:28.73539+00:00
-- url     : https://prove2.me/submissions/e7a0d1e5-b145-4180-a393-75fa2ca4a776

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoPullbackOfIsOpenImmersion
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_dc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixTransportFibre
import Theorems.hex_37.hex_f0.Thm_GlobalTheory_FlagCls_matIso_top_le
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls
open GlobalTheory.TangentOrigin
variable {K : Type} [Field K]
namespace GlobalTheory.FlagCls
theorem _root_.solution {P Q : (Sp K).Modules} (u : P ⟶ Q) [Mono u] {k : ℕ} (hP : IsVB P k) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = k) (v : ι → Γ(Q, ⊤))
    (h : ∀ t, u.app ⊤ t ∈ Submodule.span Γ(Sp K, ⊤) (Set.range v)) :
    LinearMap.range (QCoh.appLinear u ⊤) = Submodule.span Γ(Sp K, ⊤) (Set.range v) := by
  have hF : IsField Γ(Sp K, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField K)
  letI := hF.toField
  obtain ⟨U, e, hU, he⟩ := hP (IsLocalRing.closedPoint K)
  have hb := he.basis (matIso_top_le U _ hU)
  haveI : FiniteDimensional Γ(Sp K, ⊤) (Submodule.span Γ(Sp K, ⊤) (Set.range v)) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range v)
  refine Submodule.eq_of_le_of_finrank_le (K := Γ(Sp K, ⊤)) ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact h t
  · rw [LinearMap.finrank_range_of_inj (f := QCoh.appLinear u ⊤) (QCoh.injective_app_of_mono u ⊤), Module.finrank_eq_card_basis hb,
      Fintype.card_fin, ← hι]
    exact finrank_range_le_card v
end GlobalTheory.FlagCls
