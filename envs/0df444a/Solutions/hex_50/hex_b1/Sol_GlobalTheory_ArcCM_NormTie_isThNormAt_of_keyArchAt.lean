-- Prove2me | solution 1 for GlobalTheory.ArcCM.NormTie.isThNormAt_of_keyArchAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:03:52.801685+00:00
-- url     : https://prove2.me/submissions/91f89fcc-8c12-406a-bcaa-529b7b0a4a8e

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBOn
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_7d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsPolFibreOfKeyPB
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FormEqPiMulHermForm
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_6a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamLenOfIsHerm
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmMetrisedLineLengthsEqSectionLieNorms
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries ComplexOrder
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.NormTie
namespace GlobalTheory.ArcCM.NormTie
theorem _root_.solution {K K' : Type} [Field K] [NumberField K] [Field K'] {x : KeyIn K} {T abelian₂ : MLine K}
    {σ : K →+* ℂ} (h : KeyArchAt x T abelian₂ σ) (y : KeyIn K') (τ : K' →+* ℂ)
    (hy : ∀ z : KeyIn ℂ, KeyPB z x σ → KeyPB z y τ) : Arch.IsThNormAt y.P y.rig y.th τ (T.n σ ^ 2) := by
  obtain ⟨z, u, Hm, W, χ, θ, Fd, hpb, hA, hR, hF, -, hD, e, -⟩ := h
  obtain ⟨φ, he, w, hg, F, hφ, hw, h1, h2, -⟩ := hy z hpb
  exact ⟨z.P, z.rig, z.th, φ, he, w, hφ, hw, h1, h2, u, Hm, χ, θ, Fd, hA, hR, hF, hD, e⟩
end GlobalTheory.ArcCM.NormTie
